//! The `BinPcs` shape calculator, its measurements, and the generator of the plan table.
//!
//!     cargo run --release -p dsig-binfield --example binpcs_plan_table -- <mode> ...
//!
//! * `front <bit_vars> <c|q>`: for every rate and grinding level, the byte-optimal folds and final
//!   size (`pcs_plan::best_schedule`), its queries and expected proof bytes, beside the legacy
//!   shape (rate 1/4, uniform fold 3, final 6, no grinding).
//! * `time <bit_vars> <c|q> <reps> <shape>...`: commit, open and verify one claim under each shape
//!   (`rate:folds:final:pow`, `legacy`, or `plan` for the table row); the least time over `reps`
//!   runs, the proof bytes, and the size formula's exact value (asserted equal) and expectation.
//! * `grind <trials> <bits>...`: mean and largest wall time of the opening's nonce search.
//! * `measure <n_lo> <n_hi> <reps>`: the measurement table the rule reads, as TSV on stdout: per
//!   size and target the legacy shape and the byte-optimal shape of each rate without grinding,
//!   then the grinding times. The table in the tree, `examples/binpcs_plan_table.tsv`, was taken on
//!   the build box (`DSIG_THREADS=8`, `-C target-cpu=native`).
//! * `write`: applies the rule to the measurement table and writes `src/pcs_plan_rows.rs` and
//!   `lean/Dsig/ConcreteSecurity/BinPcsShipped.lean` together.
//!
//! **The rule.** Per size and target, the shape with the fewest expected proof bytes among those
//! whose prover time (commit and open) is at most [`MAX_SLOWDOWN`] times the legacy shape's and
//! whose verifier time is at most [`MAX_SLOWDOWN`] times the legacy shape's, at that size; the
//! legacy shape itself is always admissible. A rate is admitted by the measured times of its
//! byte-optimal shape without grinding, as ratios to the legacy shape's (the median over the
//! three measured sizes nearest it, [`ratios`]); a grinding level by that prover time plus the
//! measured mean time of the nonce search. Sizes above the largest measured size take its
//! verdicts: the legacy prover time grows with the size and the nonce search does not, so this
//! admits no more grinding than the measured size did.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::time::Instant;

use dsig_binfield::pcs::{self, OpenedCounts};
use dsig_binfield::pcs_plan::{best_schedule, rows::BIN_PLANS};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinPcsParams, BinTarget, BinTranscript};
use dsig_field::par;

/// The slowdown the rule allows against the legacy shape, for the prover and for the verifier.
const MAX_SLOWDOWN: f64 = 1.25;
/// The grinding levels considered.
const POW_LEVELS: &[u32] = &[0, 8, 12, 16, 18, 20, 22, 24];
/// The sizes the table covers: every size the legacy shape accepted.
const CLASSICAL_SIZES: std::ops::RangeInclusive<usize> = 13..=64;
const QROM_SIZES: std::ops::RangeInclusive<usize> = 13..=59;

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
        "plan" => return BinPcsParams::from_plan(bit_vars, target).expect("plan row"),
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

fn front(bit_vars: usize, target: BinTarget) {
    let base = legacy(bit_vars, target);
    let b = base.expected_proof_bytes(1).total();
    println!("bit_vars={bit_vars} target={target:?}");
    println!("{:<28} {:>4} {:>10} {:>7}", "shape", "q", "expected", "ratio");
    println!("{:<28} {:>4} {:>10.0} {:>7.3}  (legacy)", shape(&base), base.queries, b, 1.0);
    for rate in 1..=4 {
        for &pow in POW_LEVELS {
            if let Some(p) = best_schedule(bit_vars, target, rate, pow) {
                let e = p.expected_proof_bytes(1).total();
                println!("{:<28} {:>4} {:>10.0} {:>7.3}", shape(&p), p.queries, e, e / b);
            }
        }
    }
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
        let wire = proof.to_bytes().len();
        let formula = params.proof_bytes(claims.len(), &OpenedCounts::of(params, &proof), proof.pow_nonce != 0).total();
        assert_eq!(formula, wire as f64, "{}: the size formula and the wire disagree", shape(params));
        bytes = wire;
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
    println!("shape                         q  trees    bytes   expected  commit_ms  open_ms  verify_ms");
    for s in &args[3..] {
        let p = parse_shape(s, bit_vars, target);
        let t = time_shape(&p, &words, &claims, reps);
        println!(
            "{:<28} {:>3} {:>5} {:>8} {:>10.0} {:>10.1} {:>8.1} {:>10.2}",
            shape(&p),
            p.queries,
            p.fold_schedule.len(),
            t.bytes,
            p.expected_proof_bytes(claims.len()).total(),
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
        t.absorb(b"trial", &(i as u64).to_le_bytes());
        let start = Instant::now();
        std::hint::black_box(t.inner().find_pow_nonce(b"binpcs/pow", bits, None));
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

fn measure(args: &[String]) {
    let (lo, hi, reps): (usize, usize, usize) = (args[0].parse().unwrap(), args[1].parse().unwrap(), args[2].parse().unwrap());
    println!("# binpcs_plan_table measure {lo} {hi} {reps}: threads={}", par::threads());
    println!("# size\tbit_vars\ttarget\tlabel\tshape\tqueries\tbytes\tcommit_ms\topen_ms\tverify_ms");
    for n in lo..=hi {
        let (words, claims) = table(n);
        for target in [BinTarget::Classical128, BinTarget::Qrom128] {
            let mut shapes = vec![("legacy".to_string(), legacy(n, target))];
            for rate in 1..=4 {
                if let Some(p) = best_schedule(n, target, rate, 0) {
                    shapes.push((format!("rate{rate}"), p));
                }
            }
            for (label, p) in shapes {
                let t = time_shape(&p, &words, &claims, reps);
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
        }
    }
    for &bits in POW_LEVELS.iter().filter(|&&b| b > 0) {
        let (mean, max) = grind_times(64, bits);
        println!("grind\t{bits}\t{mean:.2}\t{max:.2}");
    }
}

/// Measured times of one shape: prover (commit and open) and verifier, milliseconds.
#[derive(Clone, Copy)]
struct Measured {
    prove: f64,
    verify: f64,
}

struct Measurements {
    /// `(bit_vars, target code, label)` to the times.
    sizes: BTreeMap<(usize, &'static str, String), Measured>,
    grind_mean: BTreeMap<u32, f64>,
}

fn read_measurements() -> Measurements {
    let src = include_str!("binpcs_plan_table.tsv");
    let mut sizes = BTreeMap::new();
    let mut grind_mean = BTreeMap::new();
    for line in src.lines().filter(|l| !l.starts_with('#') && !l.trim().is_empty()) {
        let f: Vec<&str> = line.split('\t').collect();
        match f[0] {
            "size" => {
                let t = target_code(target_of(f[2]));
                let m = Measured { prove: f[7].parse::<f64>().unwrap() + f[8].parse::<f64>().unwrap(), verify: f[9].parse().unwrap() };
                sizes.insert((f[1].parse().unwrap(), t, f[3].to_string()), m);
            }
            "grind" => {
                grind_mean.insert(f[1].parse().unwrap(), f[2].parse().unwrap());
            }
            k => panic!("unknown record {k}"),
        }
    }
    Measurements { sizes, grind_mean }
}

impl Measurements {
    /// The measured size whose verdicts `n` takes: `n` itself, else the largest measured size
    /// below it, else the smallest above.
    fn class(&self, n: usize, t: &'static str) -> usize {
        let measured: Vec<usize> = self.sizes.keys().filter(|k| k.1 == t && k.2 == "legacy").map(|k| k.0).collect();
        measured.iter().rev().find(|&&m| m <= n).or(measured.first()).copied().expect("measurements")
    }

    fn get(&self, n: usize, t: &'static str, label: &str) -> Option<Measured> {
        self.sizes.get(&(n, t, label.to_string())).copied()
    }
}

/// The ratios of a rate's measured times to the legacy shape's at a measured size `c`, as the
/// median over the three measured sizes nearest `c` (one size's timing swings by tens of
/// percent on a shared box; the median of three keeps a single swing from deciding a row).
fn ratios(m: &Measurements, c: usize, t: &'static str, label: &str) -> Option<(f64, f64)> {
    m.get(c, t, label)?;
    let mut sizes: Vec<usize> = m.sizes.keys().filter(|k| k.1 == t && k.2 == label).map(|k| k.0).collect();
    sizes.sort_by_key(|&s| (s.abs_diff(c), s));
    let (mut prove, mut verify): (Vec<f64>, Vec<f64>) = sizes
        .iter()
        .take(3)
        .filter_map(|&s| Some((m.get(s, t, "legacy")?, m.get(s, t, label)?)))
        .map(|(b, a)| (a.prove / b.prove, a.verify / b.verify))
        .unzip();
    let median = |v: &mut Vec<f64>| {
        v.sort_by(|a, b| a.partial_cmp(b).unwrap());
        v[v.len() / 2]
    };
    Some((median(&mut prove), median(&mut verify)))
}

/// The rule's choice for `(n, target)`, and the class size whose measurements decided it.
fn choose(m: &Measurements, n: usize, target: BinTarget) -> (BinPcsParams, usize) {
    let t = target_code(target);
    let class = m.class(n, t);
    let base = m.get(class, t, "legacy").expect("legacy measured");
    // The legacy shape is the reference and always admissible.
    let reference = legacy(n, target);
    let mut best = (reference.expected_proof_bytes(1).total(), reference);
    for rate in 1..=4 {
        let Some((prove, verify)) = ratios(m, class, t, &format!("rate{rate}")) else { continue };
        if verify > MAX_SLOWDOWN {
            continue;
        }
        for &pow in POW_LEVELS {
            let grind = if pow == 0 { 0.0 } else { m.grind_mean[&pow] };
            if prove * base.prove + grind > MAX_SLOWDOWN * base.prove {
                continue;
            }
            let Some(p) = best_schedule(n, target, rate, pow) else { continue };
            let bytes = p.expected_proof_bytes(1).total();
            if bytes < best.0 {
                best = (bytes, p);
            }
        }
    }
    (best.1, class)
}

fn lean_target(t: BinTarget) -> &'static str {
    match t {
        BinTarget::Classical128 => ".classical128",
        BinTarget::Qrom128 => ".qrom128",
        _ => unreachable!(),
    }
}

/// The descriptor line Lean prints for a row (`BinPcsPlan.line`), recomputed by the gate test.
fn line(p: &BinPcsParams) -> String {
    let folds: Vec<String> = p.fold_schedule.iter().map(|k| k.to_string()).collect();
    format!(
        "binpcs n={} target={} rate={} folds={} final={} pow={} q={} k={}",
        p.bit_vars,
        target_code(p.target),
        p.log_inv_rate,
        folds.join(","),
        p.final_vars,
        p.pow_bits,
        p.queries,
        p.challenge_rounds()
    )
}

const LEAN_HEAD: &str = r#"import Dsig.ConcreteSecurity.BinPcsPlan

/-!
# `BinPcs`: the shipped shapes

Generated by `cargo run --release -p dsig-binfield --example binpcs_plan_table -- write`, with
`crates/dsig-binfield/src/pcs_plan_rows.rs`; do not edit. Every row is a valid shape that meets
its target under the accounting of `Dsig.ConcreteSecurity.BinPcsPlan` and misses it with one
query fewer, by kernel reduction. The lines pinned at the end are recomputed from the Rust table
by `crates/dsig-binfield/tests/lean_binpcs_plan.rs`.
-/

namespace Dsig.ConcreteSecurity.BinPcsPlan

set_option exponentiation.threshold 4096

"#;

const LEAN_TAIL: &str = r#"
/-- Every row of the plan table is a valid shape that meets its target. -/
theorem shippedRows_meet : shippedRows.all Row.meets = true := by decide +kernel

/-- On every row of the plan table, one query fewer misses the target. -/
theorem shippedRows_tight : shippedRows.all Row.tight = true := by decide +kernel

/-- Every row of the plan table has soundness error at most `2^-128` at its target, for every
`U` meeting the three named hypotheses of `BinPcsPlan`. -/
theorem shippedRows_secure (U : Unmodelled) (hR : RbrAsAnalysed U) (hQ : QromEnvelope U)
    (hC : RomEnvelope U) :
    ∀ r ∈ shippedRows, (r.target = .classical128 → U.rom r ≤ Frac.twoNeg 128)
      ∧ (r.target = .qrom128 → U.qrom r ≤ Frac.twoNeg 128) :=
  rows_secure U hR hQ hC shippedRows shippedRows_meet

#assert_std_axioms shippedRows_meet shippedRows_tight shippedRows_secure

"#;

/// The `f64` level of `p`'s shape at `queries` queries, as `build_params` computes it.
fn level_at(p: &BinPcsParams, queries: usize) -> f64 {
    use dsig_binfield::accounting::{CLASSICAL_LOG_QUERY_BUDGET, classical_bits, qrom_bits, rbr_bits};
    let d0 = p.word_vars + p.log_inv_rate;
    match p.target {
        BinTarget::Classical128 => classical_bits(rbr_bits(queries, p.log_inv_rate, p.pow_bits as f64, d0), 400.0),
        _ => qrom_bits(rbr_bits(queries, p.log_inv_rate, (p.pow_bits / 2) as f64, d0), p.challenge_rounds(), CLASSICAL_LOG_QUERY_BUDGET, 400.0),
    }
}

/// How far from the `128`-bit threshold the `f64` accounting decides each shape's query count:
/// the least margin above it at the chosen count and below it one query fewer.
fn margins<'a>(ps: impl Iterator<Item = &'a BinPcsParams>) -> (f64, f64) {
    ps.fold((f64::INFINITY, f64::INFINITY), |(a, b), p| {
        (a.min(level_at(p, p.queries) - 128.0), b.min(128.0 - level_at(p, p.queries - 1)))
    })
}

fn write() {
    let m = read_measurements();
    let mut rows: Vec<(BinPcsParams, String)> = Vec::new();
    for target in [BinTarget::Classical128, BinTarget::Qrom128] {
        let sizes = if target == BinTarget::Classical128 { CLASSICAL_SIZES } else { QROM_SIZES };
        for n in sizes {
            let (p, class) = choose(&m, n, target);
            let base = legacy(n, target);
            let (e, b) = (p.expected_proof_bytes(1).total(), base.expected_proof_bytes(1).total());
            let note = format!(
                "n = {n}, {}: {b:.0} -> {e:.0} expected bytes ({:+.1}%), times of n = {class}",
                target_code(target),
                100.0 * (e / b - 1.0)
            );
            rows.push((p, note));
        }
    }

    let mut rs = String::new();
    writeln!(rs, "//! The shipped `BinPcs` shapes, one per size and target.").unwrap();
    writeln!(rs, "//!").unwrap();
    writeln!(rs, "//! Generated by `cargo run --release -p dsig-binfield --example binpcs_plan_table -- write`").unwrap();
    writeln!(rs, "//! from `examples/binpcs_plan_table.tsv`; do not edit. The same command writes the Lean rows,").unwrap();
    writeln!(rs, "//! `lean/Dsig/ConcreteSecurity/BinPcsShipped.lean`.").unwrap();
    writeln!(rs).unwrap();
    writeln!(rs, "use super::BinPlan;").unwrap();
    writeln!(rs, "use crate::pcs::BinTarget::{{Classical128, Qrom128}};").unwrap();
    writeln!(rs).unwrap();
    for (_, note) in &rows {
        writeln!(rs, "// {note}").unwrap();
    }
    writeln!(rs, "pub const BIN_PLANS: &[BinPlan] = &[").unwrap();
    for (p, _) in &rows {
        let folds: Vec<String> = p.fold_schedule.iter().map(|k| k.to_string()).collect();
        let t = if p.target == BinTarget::Classical128 { "Classical128" } else { "Qrom128" };
        writeln!(
            rs,
            "    BinPlan {{ bit_vars: {}, target: {t}, log_inv_rate: {}, folds: &[{}], final_vars: {}, pow_bits: {}, queries: {} }},",
            p.bit_vars,
            p.log_inv_rate,
            folds.join(", "),
            p.final_vars,
            p.pow_bits,
            p.queries
        )
        .unwrap();
    }
    writeln!(rs, "];").unwrap();

    let mut ln = String::new();
    ln.push_str(LEAN_HEAD);
    writeln!(ln, "/-- The plan table, `crates/dsig-binfield/src/pcs_plan_rows.rs` (`BIN_PLANS`), in its order. -/").unwrap();
    writeln!(ln, "def shippedRows : List Row :=").unwrap();
    for (i, (p, _)) in rows.iter().enumerate() {
        let folds: Vec<String> = p.fold_schedule.iter().map(|k| k.to_string()).collect();
        writeln!(
            ln,
            "  {}⟨{}, {}, {}, [{}], {}, {}, {}⟩{}",
            if i == 0 { "[" } else { " " },
            p.bit_vars,
            lean_target(p.target),
            p.log_inv_rate,
            folds.join(", "),
            p.final_vars,
            p.pow_bits,
            p.queries,
            if i + 1 == rows.len() { "]" } else { "," }
        )
        .unwrap();
    }
    ln.push_str(LEAN_TAIL);
    writeln!(ln, "/--").unwrap();
    for (i, (p, _)) in rows.iter().enumerate() {
        writeln!(ln, "{}{}", if i == 0 { "info: " } else { "" }, line(p)).unwrap();
    }
    writeln!(ln, "-/").unwrap();
    writeln!(ln, "#guard_msgs in").unwrap();
    writeln!(ln, "#eval IO.println (\"\\n\".intercalate (shippedRows.map Row.line))").unwrap();
    writeln!(ln).unwrap();
    writeln!(ln, "end Dsig.ConcreteSecurity.BinPcsPlan").unwrap();

    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    std::fs::write(root.join("src/pcs_plan_rows.rs"), rs).expect("write rows");
    std::fs::write(root.join("../../lean/Dsig/ConcreteSecurity/BinPcsShipped.lean"), ln).expect("write lean");
    for (_, note) in &rows {
        println!("{note}");
    }
    let (above, below) = margins(rows.iter().map(|(p, _)| p));
    println!("float margins: least level - 128 at a row's count {above:.3e} bits; least 128 - level one query below {below:.3e} bits");
    println!("wrote {} rows (the table had {})", rows.len(), BIN_PLANS.len());
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("front") => front(args[1].parse().unwrap(), target_of(&args[2])),
        Some("time") => time(&args[1..]),
        Some("grind") => grind(&args[1..]),
        Some("measure") => measure(&args[1..]),
        Some("write") => write(),
        _ => panic!("usage: binpcs_plan_table front|time|grind|measure|write ..."),
    }
}
