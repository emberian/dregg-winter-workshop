//! One commitment and opening of a table whose live words fill `L` of its `2^f0` first-stage rows:
//! the whole table committed by [`pcs::commit`] (`full`) or only the live rows by
//! [`commit_prefix`] (`prefix`), at a shipped plan row. One mode a process, so that peak memory is
//! the mode's; a runner interleaves them.
//!
//! `prefix_rows <full|prefix> <bit_vars> <classical128|everyday80|qrom128> <chain|offchain> <live_rows> <claims> <reps>`,
//! or the same words in `PREFIX_ROWS` to the test binary (`cargo test --example prefix_rows`).

use std::time::Instant;

use dsig_binfield::ext::BinExt;
use dsig_binfield::gf64::GF2_64;
use dsig_binfield::pcs::{self, BinPcsParams, BinTarget};
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::pcs_prefix::{PrefixBinPcs, commit_prefix, open_prefix, verify_prefix};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::transcript::BinTranscript;
use dsig_field::rng::SplitMix64;

fn main() {
    run(&std::env::args().collect::<Vec<_>>());
}

#[test]
fn from_env() {
    if let Ok(words) = std::env::var("PREFIX_ROWS") {
        let a: Vec<String> = std::iter::once(String::new()).chain(words.split_whitespace().map(String::from)).collect();
        run(&a);
    }
}

fn run(a: &[String]) {
    let mode = a[1].as_str();
    let bit_vars: usize = a[2].parse().unwrap();
    let target = match a[3].as_str() {
        "classical128" => BinTarget::Classical128,
        "everyday80" => BinTarget::Everyday80,
        "qrom128" => BinTarget::Qrom128,
        t => panic!("target {t}"),
    };
    let dest = match a[4].as_str() {
        "chain" => Destination::Chain,
        _ => Destination::Offchain,
    };
    let live_rows: usize = a[5].parse().unwrap();
    let n_claims: usize = a[6].parse().unwrap();
    let reps: usize = a[7].parse().unwrap();

    let params = BinPcsParams::for_destination(bit_vars, target, dest).unwrap();
    let f0 = params.fold_schedule[0];
    let row_words = 1usize << (params.word_vars - f0);
    let mut rng = SplitMix64::new(0x7111_0001);
    let mut words = vec![0u64; 1 << params.word_vars];
    for w in &mut words[..live_rows * row_words] {
        *w = rng.next_u64();
    }
    let claims: Vec<(Vec<BinExt>, BinExt)> = (0..n_claims)
        .map(|_| {
            let z: Vec<BinExt> = (0..bit_vars).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            let v = mle_eval_bits(&words, &z);
            (z, v)
        })
        .collect();
    println!(
        "{mode} 2^{bit_vars} {target:?} {dest:?}: rate 1/{}, folds {:?}, final {}, pow {}, queries {}, rows {live_rows}/{} of 2^{} words",
        1 << params.log_inv_rate,
        params.fold_schedule,
        params.final_vars,
        params.pow_bits,
        params.queries,
        1 << f0,
        params.word_vars - f0,
    );
    for rep in 0..reps {
        let (commit_ms, open_ms, verify_ms, bytes) = match mode {
            "full" => {
                let t0 = Instant::now();
                let (c, s) = pcs::commit(&params, &words);
                let cm = t0.elapsed();
                let t0 = Instant::now();
                let p = pcs::open(&params, &s, &claims, &mut BinTranscript::new(b"prefix-rows")).unwrap();
                let om = t0.elapsed();
                drop(s);
                let t0 = Instant::now();
                pcs::verify(&params, &c, &claims, &p, &mut BinTranscript::new(b"prefix-rows")).unwrap();
                (cm, om, t0.elapsed(), p.to_bytes().len())
            }
            "prefix" => {
                let plan = PrefixBinPcs::new(params.clone(), live_rows).unwrap();
                let live = &words[..live_rows * row_words];
                let t0 = Instant::now();
                let (c, s) = commit_prefix(&plan, live).unwrap();
                let cm = t0.elapsed();
                let t0 = Instant::now();
                let p = open_prefix(&s, &claims, &mut BinTranscript::new(b"prefix-rows")).unwrap();
                let om = t0.elapsed();
                drop(s);
                let t0 = Instant::now();
                verify_prefix(&plan, &c, &claims, &p, &mut BinTranscript::new(b"prefix-rows")).unwrap();
                (cm, om, t0.elapsed(), p.byte_len())
            }
            m => panic!("mode {m}"),
        };
        println!(
            "rep {rep}: commit {:.1} ms, open {:.1} ms, verify {:.2} ms, proof {bytes} B",
            commit_ms.as_secs_f64() * 1e3,
            open_ms.as_secs_f64() * 1e3,
            verify_ms.as_secs_f64() * 1e3
        );
    }
}
