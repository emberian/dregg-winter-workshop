//! Deterministic uniform opening, including the prover's general position check.
//! Run `node dsig-v2/crates/dsig-binfield/tests/uniform_kat.mjs [repetitions]` from the root.
//! stdout carries root, proof and next transcript challenge per case. stderr gives
//! field bits, claims, repetition, commit ns and total commit + bound opening ns.
//! Fixtures and verification are outside the timer. Only test data is used.
use std::io::Write;
use std::time::Instant;

use dsig_binfield::clmul::{clmul_imul, gf64_mul_add_rows};
use dsig_binfield::gf64::reduce128;
use dsig_binfield::pcs::{BoundStatement, WordClaim, uniform::UniformPlan};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinExt192, BinPcsParams, BinTarget, BinTranscript, ChallengeField, GF2_64};
use dsig_field::rng::SplitMix64;

fn check_rows() {
    let mut rng = SplitMix64::new(0xf0_32);
    for n in [1, 2, 7, 32, 33, 415] {
        for k in [0, 1, 31, 32, 33, 65] {
            let stride = n + 3;
            let src: Vec<_> = (0..k * stride).map(|_| GF2_64(rng.next_u64())).collect();
            let factors: Vec<_> = (0..k).map(|i| GF2_64(if i % 4 == 1 { 0 } else { rng.next_u64() })).collect();
            let mut dst: Vec<_> = (0..n).map(|_| GF2_64(rng.next_u64())).collect();
            let mut expected = dst.clone();
            for (row, a) in src.chunks(stride).zip(&factors) {
                for (y, x) in expected.iter_mut().zip(row) {
                    y.0 ^= reduce128(clmul_imul(a.0, x.0));
                }
            }
            gf64_mul_add_rows(&mut dst, &src, stride, &factors);
            assert_eq!(dst, expected, "{k} x {n}");
        }
    }
}

fn opening<E: ChallengeField>(plan: UniformPlan, count: usize, repetitions: usize) -> Vec<u8> {
    let mut rng = SplitMix64::new(0x5349_4d44);
    let table: Vec<_> = (0..1 << plan.params.word_vars).map(|_| rng.next_u64()).collect();
    let mut field = || {
        let mut x = E::ZERO;
        x.words_mut().iter_mut().for_each(|w| w.0 = rng.next_u64());
        x
    };
    let claims: Vec<_> = (0..count)
        .map(|_| {
            let z: Vec<_> = (0..plan.params.bit_vars).map(|_| field()).collect();
            let y = mle_eval_bits(&table, &z);
            (z, y)
        })
        .collect();
    let terms: Vec<_> = (0..table.len())
        .filter(|&i| !plan.is_uniform(i))
        .take(10)
        .map(|i| (i, field()))
        .collect();
    let value = terms.iter().fold(E::ZERO, |s, &(i, a)| s ^ a.mul_gf64(GF2_64(table[i])));
    let words = WordClaim { terms, value };
    let mut first = Vec::new();
    for i in 0..repetitions {
        let mut pads = table.iter().enumerate().filter(|&(j, _)| plan.is_uniform(j));
        let mut tp = BinTranscript::new(b"dsig/uniform-kat");
        let start = Instant::now();
        let (comm, state) = plan.commit(&table, || *pads.next().unwrap().1);
        let committed = start.elapsed();
        let bind = |t: &mut BinTranscript| BoundStatement::bind_with(&plan.params, &comm, t, b"params", b"root", |_| {}, |_| {});
        let bound = bind(&mut tp);
        let proof = plan.open_bound(&bound, &state, &claims, Some(&words), &mut tp).unwrap();
        let elapsed = start.elapsed();
        eprintln!("prove {} {count} {i} {} {}", E::BITS, committed.as_nanos(), elapsed.as_nanos());

        let mut tv = BinTranscript::new(b"dsig/uniform-kat");
        let bound = bind(&mut tv);
        plan.verify_bound(&bound, &comm, &claims, Some(&words), &proof, &mut tv).unwrap();
        let next = tp.challenge_bytes32();
        assert_eq!(next, tv.challenge_bytes32());
        let bytes = [comm.root.as_slice(), &proof.to_bytes(), &next].concat();
        if i == 0 {
            first = bytes;
        } else {
            assert!(bytes == first, "proof changed on repetition {i}");
        }
    }
    first
}

fn vectors(n: usize) -> Vec<u8> {
    assert!(n > 0);
    #[cfg(target_arch = "wasm32")]
    assert_eq!(dsig_binfield::clmul::clmul_tier(), "wasm-simd128");
    check_rows();
    let small = BinPcsParams::new_with_schedule(19, 4, vec![5], 8, BinTarget::Common128, 8).unwrap();
    let a = opening::<BinExt192>(UniformPlan::from_params(small, 16).unwrap(), 1, n);
    let b = opening::<BinExt>(UniformPlan::for_slab_128(19, BinTarget::Classical128).unwrap(), 1, n);
    let c = opening::<BinExt>(UniformPlan::for_slab_128(20, BinTarget::Classical128).unwrap(), 2, n);
    let bytes = [a, b, c].concat();
    // Pinned on the native prover before the SIMD row and dot-product changes.
    let expected = "d6da52ff88fe6f53947ff8992790c59d285e88c2ebde3315f1e89c7d3b2550a05257e51915807cf4344944c92ef6413b491e";
    let digest = dsig_field::keccak::digest50_framed(b"dsig/uniform-kat", &[&bytes]);
    assert_eq!(digest.iter().map(|b| format!("{b:02x}")).collect::<String>(), expected);
    bytes
}

fn main() {
    let n = std::env::args().nth(1).map_or(1, |s| s.parse().unwrap());
    std::io::stdout().write_all(&vectors(n)).unwrap();
}

#[test]
fn uniform_openings_match_known_answers() {
    vectors(1);
}
