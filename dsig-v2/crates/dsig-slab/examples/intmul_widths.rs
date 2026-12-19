//! The multiplier (`IntMulCo`) on `2^n` listed `64 x 64 -> 128` rows at either challenge field,
//! transparent, without the opening: prove time per run, verify time, proof bytes and the proof's
//! digest. With `DSIG_SLAB_TRACE=1` the prover prints its phases (trees, trees from the root, base
//! trees built, Frobenius step, base trees, bits and gathers).
//!
//! `intmul_widths <320|192> <n> [runs]`. One process per field and size, so that `perf stat
//! -e instructions:u,cycles:u` counts one configuration; the first run, which builds the field's
//! tables, is not timed.

use dsig_binfield::{BinExt, BinExt192, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::intmul::{IntMulCo, MulField, MulShape};
use dsig_slab::layout::Layout;
use dsig_slab::slab::{Bits, CoProver, CoVerifier};

fn run<E: MulField>(n: usize, runs: usize) {
    let shape = MulShape::WORD;
    let rows = 1usize << n;
    let rw = shape.row_words();
    let word_vars = (rows * rw).next_power_of_two().trailing_zeros() as usize;
    let layout = Layout::new(&[("w", 6 + word_vars), ("mask", shape.mask_segment_vars_in::<E>())]).unwrap();
    let co = IntMulCo::<E>::new(&layout, "w", "mask", shape, (0..(rows * rw) as u32).collect()).unwrap();
    let mut rng = XofRng::from_seed([0x5e; 32]);
    let mut words = vec![0u64; layout.words()];
    let base = layout.word_range(co.seg).start;
    for x in 0..rows {
        let (a, b) = (rng.next_u64(), rng.next_u64());
        let c = u128::from(a) * u128::from(b);
        words[base + x * rw..base + (x + 1) * rw].copy_from_slice(&[a, b, c as u64, (c >> 64) as u64]);
    }
    co.fill_mask(&layout, &mut words, &mut rng);
    let bits = Bits { layout: &layout, words: &words };
    let prove = || {
        let mut t = BinTranscript::new(b"intmul-widths");
        let t0 = std::time::Instant::now();
        let (proof, claims) = CoProver::<E>::prove(&co, &bits, &mut XofRng::from_seed([7; 32]), &mut t).unwrap();
        (t0.elapsed().as_secs_f64() * 1e3, proof, claims)
    };
    let (_, proof, claims) = prove();
    let mut times = Vec::with_capacity(runs);
    for _ in 0..runs {
        let (ms, p, _) = prove();
        assert_eq!(p, proof, "the prover is deterministic");
        times.push(ms);
    }
    times.sort_by(f64::total_cmp);
    let mut t = BinTranscript::new(b"intmul-widths");
    let t0 = std::time::Instant::now();
    let got = CoVerifier::<E>::verify(&co, &layout, &proof, &mut t).unwrap();
    let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    assert_eq!(got, claims);
    let bytes = proof.to_bytes();
    let mut digest = [0u8; 32];
    dsig_field::keccak::turboshake256(&bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
    let median = times[times.len() / 2];
    println!(
        "field {} rows 2^{n} runs {runs} prove_ms min {:.3} median {:.3} max {:.3} us_per_row {:.3} verify_ms {verify_ms:.3} proof_bytes {} digest {}",
        E::BITS,
        times[0],
        median,
        times[times.len() - 1],
        1e3 * median / rows as f64,
        bytes.len(),
        digest.iter().map(|b| format!("{b:02x}")).collect::<String>(),
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: intmul_widths <320|192> <n> [runs]";
    let field: usize = args.get(1).and_then(|s| s.parse().ok()).expect(usage);
    let n: usize = args.get(2).and_then(|s| s.parse().ok()).expect(usage);
    let runs: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(5).max(1);
    match field {
        320 => run::<BinExt>(n, runs),
        192 => run::<BinExt192>(n, runs),
        _ => panic!("{usage}"),
    }
}
