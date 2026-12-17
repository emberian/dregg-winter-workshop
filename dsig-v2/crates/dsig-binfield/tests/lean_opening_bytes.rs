//! Gate between the Lean cost model's byte count of an opening and real proofs.
//!
//! `lean/Dsig/Cost/Measured.lean` states, for a set of rows, both encodings and one and two
//! claims, the bytes of a `BinPcs` proof as an affine function of its per-stage counts
//! (`Dsig.Cost.Opening.linearBytes`), and pins one line per case with `#guard_msgs`:
//! `bytes n= target= rate= folds= final= pow= q= enc= claims= const= fibers= siblings=`. This
//! test opens a random table at each case and requires `BinPcsProof::to_bytes().len()` to be the
//! constant plus the coefficients times the counts `OpenedCounts::of` reads off the proof.

use dsig_binfield::pcs::{OpenedCounts, OpeningEncoding, commit, open, verify};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinPcsParams, BinTarget, BinTranscript, GF2_64};
use dsig_field::rng::SplitMix64;

const LEAN: &str = include_str!("../../../lean/Dsig/Cost/Measured.lean");

fn field<'a>(line: &'a str, key: &str) -> &'a str {
    line.split_whitespace()
        .find_map(|kv| kv.strip_prefix(key).and_then(|r| r.strip_prefix('=')))
        .unwrap_or_else(|| panic!("{key} in {line}"))
}

fn list<T: core::str::FromStr>(s: &str) -> Vec<T>
where
    T::Err: core::fmt::Debug,
{
    s.split(',').map(|x| x.parse().unwrap()).collect()
}

#[test]
fn the_bytes_of_real_proofs_are_the_lean_linear_form() {
    let lines: Vec<&str> =
        LEAN.lines().map(|l| l.trim().trim_start_matches("info: ")).filter(|l| l.starts_with("bytes ")).collect();
    assert!(lines.len() >= 24, "pinned cases");
    let mut rng = SplitMix64::new(0x1EA4_B17E);
    for line in lines {
        let n: usize = field(line, "n").parse().unwrap();
        let target = match field(line, "target") {
            "c" => BinTarget::Classical128,
            "q" => BinTarget::Qrom128,
            t => panic!("target {t}"),
        };
        let params = BinPcsParams::new_with_schedule(
            n,
            field(line, "rate").parse().unwrap(),
            list(field(line, "folds")),
            field(line, "final").parse().unwrap(),
            target,
            field(line, "pow").parse().unwrap(),
        )
        .unwrap();
        assert_eq!(params.queries, field(line, "q").parse::<usize>().unwrap(), "{line}");
        let params = params.with_encoding(match field(line, "enc") {
            "merged" => OpeningEncoding::Merged,
            "canopy" => OpeningEncoding::CanopyPaths,
            e => panic!("encoding {e}"),
        });
        let claims_n: usize = field(line, "claims").parse().unwrap();
        let constant: i64 = field(line, "const").parse().unwrap();
        let fib: Vec<i64> = list(field(line, "fibers"));
        let sib: Vec<i64> = list(field(line, "siblings"));

        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let claims: Vec<(Vec<BinExt>, BinExt)> = (0..claims_n)
            .map(|_| {
                let z: Vec<BinExt> =
                    (0..n).map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect();
                let v = mle_eval_bits(&words, &z);
                (z, v)
            })
            .collect();
        let proof = open(&params, &state, &claims, &mut BinTranscript::new(b"lean-opening-bytes")).unwrap();
        verify(&params, &comm, &claims, &proof, &mut BinTranscript::new(b"lean-opening-bytes")).unwrap();
        let counts = OpenedCounts::of(&params, &proof);
        assert_eq!(counts.len(), fib.len(), "{line}");
        let predicted = constant
            + counts.iter().zip(&fib).map(|(c, k)| c.fibers as i64 * k).sum::<i64>()
            + counts.iter().zip(&sib).map(|(c, k)| c.siblings as i64 * k).sum::<i64>();
        assert_eq!(proof.to_bytes().len() as i64, predicted, "{line}: counts {counts:?}");
    }
}
