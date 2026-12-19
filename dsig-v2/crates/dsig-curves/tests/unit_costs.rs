//! Measured unit costs of the slab prover for the curve work: a `64 x 64 -> 128` multiplication row
//! (`IntMulCo`), a carry row (`WordAndCo`), a byte lookup (a slab circuit shout table, an indexed `PointerLinkCo`), one field
//! multiplication modulo `2^255 - 19`, a `GF(2^320)` product (`BinExtMulCo`) and a
//! `Keccak-p[1600, 12]` permutation (`KeccakSponge1BlockCo`).
//!
//! Each `measure_*` test is ignored by default; run them one at a time on a quiet machine:
//! `cargo test -p dsig-curves --test unit_costs -- --ignored --nocapture --test-threads 1`.
//! Marginal costs come from two sizes of the same circuit: `(t(n2) - t(n1)) / (n2 - n1)`, so the
//! fixed cost of the commitment's setup and the opening's queries cancels.
//!
//! The `SLBC` rows run through `dsig_slab::slab_circuit` in its default hiding mode (as every
//! Lean-emitted circuit does); the `GF(2^320)` and Keccak rows run transparently, as in
//! `dsig-v2/notes/recursion.md` section 1.4.

use std::time::Instant;

use dsig_binfield::{BinExt, BinTarget, BinTranscript, BinZkProfile};
use dsig_curves::{
    Artifact, BENCH_ADC_4096, BENCH_ADC_16384, BENCH_MUL_1024, BENCH_MUL_4096, BENCH_READ_4096, BENCH_READ_16384, BENCH_WIDE_1024, BENCH_WIDE_4096,
    FIELDMUL_CHAIN_32, FIELDMUL_CHAIN_128, Recipe, curve_hints,
};
use dsig_field::rng::XofRng;
use dsig_slab::binext_mul::{BinExtLin, BinExtMulCo, BinExtSystem};
use dsig_slab::slab_circuit::{LoadedSlabCircuit, prove_slab_circuit, verify_slab_circuit};
use dsig_slab::{KeccakSponge1BlockCo, Layout, SlabProver, SlabVerifier};

struct Run {
    prove_ms: f64,
    verify_ms: f64,
    proof_bytes: usize,
    table_bits: usize,
}

fn machine() -> String {
    format!(
        "threads {:?}, DSIG_THREADS {:?}",
        std::thread::available_parallelism().map(|n| n.get()).ok(),
        std::env::var("DSIG_THREADS").ok()
    )
}

/// Prove and verify one emitted circuit on inputs from `input`, best of `reps` provings.
fn run_slbc(name: &str, input: &dyn Fn(usize, &mut XofRng) -> u64, reps: usize) -> Run {
    let a = Artifact::load(name).unwrap();
    let c = LoadedSlabCircuit::from_slbc_bytes(&a.slbc).unwrap();
    let r = Recipe::from_bytes(&a.wrec).unwrap();
    let mut rng = XofRng::from_seed([77; 32]);
    let inputs: Vec<u64> = (0..r.input_words).map(|i| input(i, &mut rng)).collect();
    let w = r.run(&inputs, &curve_hints).unwrap();
    let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
    c.check_witness(&io, &w).unwrap();
    let table_bits = c.build_plan(&io).unwrap().layout.bit_vars();
    let profile = BinZkProfile::Everyday80;
    let mut best = f64::MAX;
    let mut proof = None;
    for _ in 0..reps {
        let t0 = Instant::now();
        let pr = prove_slab_circuit(&c, &io, &w, b"unit-costs", profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        best = best.min(t0.elapsed().as_secs_f64() * 1e3);
        proof = Some(pr);
    }
    let proof = proof.unwrap();
    let t1 = Instant::now();
    verify_slab_circuit(&c, &io, b"unit-costs", profile, dsig_binfield::Destination::Offchain, &proof).unwrap();
    Run { prove_ms: best, verify_ms: t1.elapsed().as_secs_f64() * 1e3, proof_bytes: proof.byte_len(), table_bits }
}

fn report(label: &str, unit: &str, n1: usize, r1: &Run, n2: usize, r2: &Run) {
    let dn = (n2 - n1) as f64;
    println!(
        "{label}: n={n1}: prove {:.1} ms, verify {:.1} ms, proof {} B, table 2^{} bits | n={n2}: prove {:.1} ms, verify {:.1} ms, proof {} B, table 2^{} bits | marginal per {unit}: prove {:.2} us, proof {:.2} B | {}",
        r1.prove_ms,
        r1.verify_ms,
        r1.proof_bytes,
        r1.table_bits,
        r2.prove_ms,
        r2.verify_ms,
        r2.proof_bytes,
        r2.table_bits,
        (r2.prove_ms - r1.prove_ms) * 1e3 / dn,
        (r2.proof_bytes as f64 - r1.proof_bytes as f64) / dn,
        machine()
    );
}

fn any_word(_: usize, rng: &mut XofRng) -> u64 {
    rng.next_u64()
}

fn byte(_: usize, rng: &mut XofRng) -> u64 {
    rng.next_u64() & 0xFF
}

#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn measure_mul_rows() {
    let (r1, r2) = (run_slbc(BENCH_MUL_1024, &any_word, 3), run_slbc(BENCH_MUL_4096, &any_word, 3));
    report("64x64 multiplication row (IntMulCo)", "row", 1024, &r1, 4096, &r2);
}

#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn measure_wide_mul_rows() {
    let (r1, r2) = (run_slbc(BENCH_WIDE_1024, &any_word, 3), run_slbc(BENCH_WIDE_4096, &any_word, 3));
    report("128x128 multiplication (one IntMulCo sum row, SLBC v4)", "row", 1024, &r1, 4096, &r2);
}

#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn measure_carry_rows() {
    let (r1, r2) = (run_slbc(BENCH_ADC_4096, &any_word, 3), run_slbc(BENCH_ADC_16384, &any_word, 3));
    report("carry row (WordAndCo)", "row", 4096, &r1, 16384, &r2);
}

#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn measure_byte_lookups() {
    let (r1, r2) = (run_slbc(BENCH_READ_4096, &byte, 3), run_slbc(BENCH_READ_16384, &byte, 3));
    report("byte lookup (indexed PointerLinkCo, 256-entry public table)", "read", 4096, &r1, 16384, &r2);
}

#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn measure_field_multiplications() {
    let (r1, r2) = (run_slbc(FIELDMUL_CHAIN_32, &any_word, 3), run_slbc(FIELDMUL_CHAIN_128, &any_word, 3));
    report("multiplication mod 2^255-19 (2 sum rows)", "field multiplication", 32, &r1, 128, &r2);
}

/// Transparent prover of one coprocessor on a fresh table: commit, coprocessor, opening.
fn transparent<C>(layout: &Layout, words: Vec<u64>, co: &C) -> (f64, f64, f64, f64)
where
    C: dsig_slab::CoProver + dsig_slab::CoVerifier<Proof = <C as dsig_slab::CoProver>::Proof>,
{
    transparent_at(BinTarget::Everyday80, layout, words, co)
}

/// [`transparent`] at `target`.
fn transparent_at<C>(target: BinTarget, layout: &Layout, words: Vec<u64>, co: &C) -> (f64, f64, f64, f64)
where
    C: dsig_slab::CoProver + dsig_slab::CoVerifier<Proof = <C as dsig_slab::CoProver>::Proof>,
{
    let mut t = BinTranscript::new(b"unit-costs");
    let t0 = Instant::now();
    let mut sp = SlabProver::commit(layout.clone(), words, target, dsig_binfield::Destination::Offchain, b"stmt", &mut t).unwrap();
    let commit_ms = t0.elapsed().as_secs_f64() * 1e3;
    let t1 = Instant::now();
    let mut prng = XofRng::from_seed([9; 32]);
    let proof = sp.run(co, &mut prng, &mut t).unwrap_or_else(|_| panic!("coprocessor"));
    let co_ms = t1.elapsed().as_secs_f64() * 1e3;
    let t2 = Instant::now();
    let opening = sp.open(&mut t).unwrap();
    let open_ms = t2.elapsed().as_secs_f64() * 1e3;
    let mut vt = BinTranscript::new(b"unit-costs");
    let t3 = Instant::now();
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, dsig_binfield::Destination::Offchain, b"stmt", &mut vt).unwrap();
    sv.run(co, &proof, &mut vt).unwrap_or_else(|_| panic!("verify coprocessor"));
    sv.finish(&opening, &mut vt).unwrap();
    (commit_ms, co_ms, open_ms, t3.elapsed().as_secs_f64() * 1e3)
}

#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn measure_binext_products() {
    for s in [12usize, 14] {
        let n = 1usize << s;
        let mut sys = BinExtSystem::new(s);
        let mut vals = vec![BinExt::ZERO; n];
        let mut seed = BinTranscript::new(b"seed");
        vals[0] = seed.challenge_ext();
        vals[1] = seed.challenge_ext();
        for i in 2..n {
            vals[i] = vals[i - 2] * vals[i - 1];
            sys.push_mul_eq(BinExtLin::slot((i - 2) as u32), BinExtLin::slot((i - 1) as u32), BinExtLin::slot(i as u32));
        }
        sys.pad_to_power_of_two();
        let layout = Layout::new(&[("m", BinExtMulCo::segment_vars(&sys))]).unwrap();
        let mut words = vec![0u64; layout.words()];
        let r = layout.word_range(layout.id("m").unwrap());
        for (i, v) in vals.iter().enumerate() {
            BinExtSystem::write_slot(&mut words[r.clone()], i, *v);
        }
        let co = BinExtMulCo::new(&layout, "m", &sys).unwrap();
        let (commit, cop, open, verify) = transparent(&layout, words, &co);
        println!(
            "GF(2^320) product row (BinExtMulCo), 2^{s} rows, table 2^{} bits: commit {commit:.1} ms, coprocessor {cop:.1} ms ({:.2} us/row), open {open:.1} ms, total {:.2} us/row, verify {verify:.1} ms | {}",
            layout.bit_vars(),
            cop * 1e3 / (n - 2) as f64,
            (commit + cop + open) * 1e3 / (n - 2) as f64,
            machine()
        );
    }
}

#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn measure_keccak_permutations() {
    for log_n in [10usize, 12] {
        let n = 1usize << log_n;
        let layout = Layout::new(&[("k", dsig_slab::KeccakCo::vars(n))]).unwrap();
        let co = KeccakSponge1BlockCo::new(dsig_slab::keccak::Variant::TurboShake12, layout.id("k").unwrap(), n, 64, 0x1F)
            .unwrap();
        let mut rng = XofRng::from_seed([5; 32]);
        let msgs: Vec<Vec<u8>> = (0..n).map(|_| (0..64).map(|_| rng.next_u64() as u8).collect()).collect();
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &msgs, &mut words);
        let (commit, cop, open, verify) = transparent(&layout, words, &co);
        println!(
            "Keccak-p[1600,12] (KeccakSponge1BlockCo), {n} permutations, table 2^{} bits: commit {commit:.1} ms, coprocessor {cop:.1} ms ({:.1} us/permutation), open {open:.1} ms, total {:.1} us/permutation, verify {verify:.1} ms | {}",
            layout.bit_vars(),
            cop * 1e3 / n as f64,
            (commit + cop + open) * 1e3 / n as f64,
            machine()
        );
    }
}

/// `IntMulCo` alone on `2^log_n` rows `a * b = c` of [`MulShape::WORD`] (four words a row, each row
/// its own words), transparently at `Everyday80` and `Common128`: commit, the coprocessor, opening
/// and verification. With `DSIG_SLAB_TRACE=1` the coprocessor's phases print to stderr
/// (`intmul trees`, `trees from the root`, `base trees built`, `frobenius step`, `base trees`,
/// `bits and gathers`), the decomposition the Binary Jolt BitZ comparison reads
/// (`~/.dww-xbus/bjmul/STATE.md`).
#[test]
#[ignore = "measurement: run on a quiet machine with --ignored --nocapture"]
fn measure_intmul_word_rows() {
    use dsig_slab::{IntMulCo, MulShape};
    for log_n in [12usize, 14, 16] {
        let rows = 1usize << log_n;
        let shape = MulShape::WORD;
        let rw = shape.row_words();
        let layout = Layout::new(&[("w", 6 + (rows * rw).trailing_zeros() as usize), ("mask", shape.mask_segment_vars())]).unwrap();
        let co = IntMulCo::new(&layout, "w", "mask", shape, (0..(rows * rw) as u32).collect()).unwrap();
        let mut rng = XofRng::from_seed([3; 32]);
        let mut words = vec![0u64; layout.words()];
        let base = layout.word_range(co.seg).start;
        for x in 0..rows {
            let (a, b) = (rng.next_u64(), rng.next_u64());
            let c = u128::from(a) * u128::from(b);
            words[base + rw * x..base + rw * (x + 1)].copy_from_slice(&[a, b, c as u64, (c >> 64) as u64]);
        }
        co.fill_mask(&layout, &mut words, &mut rng);
        for target in [BinTarget::Everyday80, BinTarget::Common128] {
            let (commit, cop, open, verify) = transparent_at(target, &layout, words.clone(), &co);
            println!(
                "64x64 multiplication row (IntMulCo alone), {target:?}, 2^{log_n} rows, table 2^{} bits: commit {commit:.1} ms, coprocessor {cop:.1} ms ({:.2} us/row), open {open:.1} ms, total {:.2} us/row, verify {verify:.1} ms | {}",
                layout.bit_vars(),
                cop * 1e3 / rows as f64,
                (commit + cop + open) * 1e3 / rows as f64,
                machine()
            );
        }
    }
}
