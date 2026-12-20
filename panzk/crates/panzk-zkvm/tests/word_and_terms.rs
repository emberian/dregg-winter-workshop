//! What a GF(2)-linear term costs the word-AND coprocessors: the same rows over the same words,
//! each row `(A & !0) ^ A = 0` with `A` one of
//!
//! * `t1`: one word;
//! * `t8w`: eight distinct words, unshifted;
//! * `t8op`: one word under eight distinct rotations;
//! * `t8wop`: eight distinct words, each under its own rotation (eight distinct ops).
//!
//! `A` appears on two sides of each row, so a row carries 2 or 16 terms. Proved flat by one
//! [`WordAndCo`] (`2^16` rows over `2^12` words) and as `2^10` lanes of one [`SimdWordAndCo`]
//! (`2^8` rows over `2^8` words per lane), on one [`SlabProver`] with the checked-lanes target,
//! best of `WORD_AND_TERMS_REPS` (default 3).
//!
//! Measured 2026-12-17 on persvati (working tree over 82eec6da8), one thread, bench mode on CPU 1
//! at 4.0 GHz, `t1` / `t8w` / `t8op` / `t8wop`. Flat (131,072 terms, then 1,048,576): the
//! coprocessor's prover 17.4 / 29.2 / 31.6 / 32.6 ms, its verifier 13.7 / 47.5 / 49.6 / 49.4 ms.
//! SIMD (512 template terms, then 4,096): prover 53.5 / 57.2 / 58.6 / 57.7 ms, verifier 1.40 /
//! 1.53 / 1.54 / 1.54 ms. Proof bytes do not change (4,240 flat, 4,160 SIMD). So a term costs
//! per term of a row's linear forms, not per committed word and hardly per distinct shift:
//! about 14 ns of prover time per term per row the prover expands (eight rotations instead of
//! one add 2 to 3 ms over 2^16 rows), and about 37 ns of verifier time per flat term or per
//! template term; under SIMD the rows over all lanes dominate the prover and the verifier never
//! sees the lanes' terms.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test word_and_terms -- --ignored --nocapture
//! ```
use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::word_ops::{ShiftOp, SimdWordAndCo, WordAndCo, WordLin, WordSystem};
use dsig_slab::{CoProver, CoVerifier, Layout, SlabProver, SlabVerifier};

const STATEMENT: &[u8] = b"panzk-zkvm/word-and-terms/v1";

#[derive(Clone, Copy, Debug)]
enum Terms {
    T1,
    T8w,
    T8op,
    T8wop,
}

/// `rows` rows over `words` words; row `i` reads words from `(37 i) mod words`.
fn system(words: usize, rows: usize, terms: Terms) -> WordSystem {
    let mut sys = WordSystem::new(words);
    for i in 0..rows {
        let base = (i * 37) % words;
        // 97 is odd, so `base + 97 j` are distinct for j < 8 whenever `words` is a power of two >= 8.
        let word = |j: usize| (base + 97 * j) % words;
        let rot = |j: usize| ShiftOp::Rotr64(7 * j as u8 + 1);
        let a = WordLin {
            terms: match terms {
                Terms::T1 => vec![(base, ShiftOp::Id)],
                Terms::T8w => (0..8).map(|j| (word(j), ShiftOp::Id)).collect(),
                Terms::T8op => (0..8).map(|j| (base, rot(j))).collect(),
                Terms::T8wop => (0..8).map(|j| (word(j), rot(j))).collect(),
            },
            constant: 0,
        };
        sys.push_lin(&a, &WordLin::from_const(!0), &a);
    }
    sys
}

struct Cost {
    commit: Duration,
    rows: Duration,
    open: Duration,
    verify: Duration,
    rows_bytes: usize,
    opening_bytes: usize,
}

fn run<C>(layout: &Layout, words: Vec<u64>, co: &C, bytes: impl Fn(&<C as CoProver>::Proof) -> usize) -> Cost
where
    C: CoProver + CoVerifier<Proof = <C as CoProver>::Proof>,
    <C as CoProver>::Error: std::fmt::Debug,
    <C as CoVerifier>::Error: std::fmt::Debug,
{
    let target = BinTarget::Everyday80;
    let mut rng = XofRng::from_seed([0x7e; 32]);
    let mut t = BinTranscript::new(STATEMENT);
    let s = Instant::now();
    let mut sp = SlabProver::commit(layout.clone(), words, target, dsig_binfield::Destination::Offchain, STATEMENT, &mut t).unwrap();
    let commit = s.elapsed();
    let s = Instant::now();
    let proof = sp.run(co, &mut rng, &mut t).unwrap();
    let rows = s.elapsed();
    let s = Instant::now();
    let opening = sp.open(&mut t).unwrap();
    let open = s.elapsed();
    let s = Instant::now();
    let mut tv = BinTranscript::new(STATEMENT);
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, dsig_binfield::Destination::Offchain, STATEMENT, &mut tv).unwrap();
    sv.run(co, &proof, &mut tv).unwrap();
    sv.finish(&opening, &mut tv).unwrap();
    let verify = s.elapsed();
    Cost { commit, rows, open, verify, rows_bytes: bytes(&proof), opening_bytes: opening.byte_len() }
}

fn report(shape: &str, terms: Terms, sys: &WordSystem, all: Vec<Cost>) {
    let ms = |d: Duration| d.as_secs_f64() * 1e3;
    let rows_ms: Vec<f64> = all.iter().map(|c| ms(c.rows)).collect();
    let verify_ms: Vec<f64> = all.iter().map(|c| ms(c.verify)).collect();
    let min = |v: &[f64]| v.iter().copied().fold(f64::INFINITY, f64::min);
    let c = &all[0];
    eprintln!(
        "TERMS shape={shape} terms={terms:?} rows={} words={} system_terms={} commit_ms={:.3} rows_ms={:.3} open_ms={:.3} verify_ms={:.3} rows_bytes={} opening_bytes={} reps_rows_ms={rows_ms:.3?} reps_verify_ms={verify_ms:.3?}",
        sys.num_rows(),
        sys.word_count,
        sys.num_terms(),
        ms(all.iter().map(|c| c.commit).min().unwrap()),
        min(&rows_ms),
        ms(all.iter().map(|c| c.open).min().unwrap()),
        min(&verify_ms),
        c.rows_bytes,
        c.opening_bytes,
    );
}

fn random_words(n: usize, seed: u8) -> Vec<u64> {
    let mut rng = XofRng::from_seed([seed; 32]);
    (0..n).map(|_| rng.next_u64()).collect()
}

#[test]
#[ignore = "measurement"]
fn word_and_term_cost() {
    let reps: usize = std::env::var("WORD_AND_TERMS_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    for terms in [Terms::T1, Terms::T8w, Terms::T8op, Terms::T8wop] {
        // Flat: 2^16 rows over 2^12 words.
        let sys = system(1 << 12, 1 << 16, terms);
        let layout = Layout::new(&[("words", WordAndCo::segment_vars(&sys))]).unwrap();
        let co = WordAndCo::new(&layout, "words", &sys).unwrap();
        let witness = random_words(sys.word_count, 1);
        assert!(sys.eval_check(&witness));
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &witness, &mut words);
        let all = (0..reps).map(|_| run(&layout, words.clone(), &co, |p| p.byte_len())).collect();
        report("flat", terms, &sys, all);

        // SIMD: 2^10 lanes of 2^8 rows over 2^8 words.
        let lane_vars = 10;
        let sys = system(1 << 8, 1 << 8, terms);
        let layout = Layout::new(&[("lanes", sys.simd_segment_vars(lane_vars))]).unwrap();
        let co = SimdWordAndCo::new(&layout, "lanes", &sys, lane_vars).unwrap();
        let all_words = random_words(sys.word_count << lane_vars, 2);
        let lanes: Vec<&[u64]> = all_words.chunks_exact(sys.word_count).collect();
        assert!(lanes.iter().all(|w| sys.eval_check(w)));
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &lanes, &mut words);
        let all = (0..reps).map(|_| run(&layout, words.clone(), &co, |p| p.byte_len())).collect();
        report("simd", terms, &sys, all);
    }
}
