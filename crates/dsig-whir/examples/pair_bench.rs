//! `pair_bench <n> <UD|JL>`: two zero-knowledge commitments of `2^n` random cells, opened by
//! two single openings and by one [`dsig_whir::pair::open_pair`], with proof bytes and times.
//! The pair uses the single schedule's own round-0 fold and the folds of its later rounds, the
//! last one larger by one (the stacked oracle has one more variable).

use std::time::Instant;

use dsig_field::poly::mle_eval_base;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::pair::{PairParams, open_pair, verify_pair};
use dsig_whir::{Regime, WhirParams, commit, open, verify};

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: pair_bench <n> <UD|JL>";
    let n: usize = args.get(1).and_then(|a| a.parse().ok()).expect(usage);
    let regime = match args.get(2).map(String::as_str) {
        Some("JL") => Regime::JohnsonLinear,
        Some("UD") => Regime::UniqueDecoding,
        _ => panic!("{usage}"),
    };
    let single = WhirParams::with_regime(n, regime, true).expect("single schedule");
    let s = &single.schedule;
    let mut g: Vec<usize> = s.rounds[1..].iter().map(|r| r.fold_vars).collect();
    *g.last_mut().unwrap() += 1;
    let pair = PairParams::new(s.config, s.rounds[0].log_domain, s.rounds[0].fold_vars, g).expect("pair schedule");
    let pair_single = pair.single();
    println!(
        "n={n} {regime:?}: single queries {:?}; pair round-0 queries {}, G queries {:?}, bound {} bytes, QROM {:.2}",
        s.rounds.iter().map(|r| r.queries).collect::<Vec<_>>(),
        pair.schedule.single.rounds[0].queries,
        pair.schedule.g_rounds.iter().map(|r| r.queries).collect::<Vec<_>>(),
        pair.schedule.proof_bytes_max,
        pair.schedule.qrom_bits
    );

    let mut rng = XofRng::from_seed([7; 32]);
    let tables: Vec<Vec<Fp>> = (0..2).map(|_| (0..1usize << n).map(|_| rng.fp()).collect()).collect();
    let claims: Vec<Vec<(Vec<Ext5>, Ext5)>> = tables
        .iter()
        .map(|t| {
            (0..4)
                .map(|_| {
                    let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
                    let v = mle_eval_base(t, &z);
                    (z, v)
                })
                .collect()
        })
        .collect();

    let mut single_bytes = 0;
    let t0 = Instant::now();
    let mut verify_single = std::time::Duration::ZERO;
    for (x, table) in tables.iter().enumerate() {
        let (c, st) = commit(&single, table, &mut rng);
        let proof = open(&single, st, &claims[x], &mut Transcript::new(b"bench")).expect("open");
        let tv = Instant::now();
        verify(&single, &c, &claims[x], &proof, &mut Transcript::new(b"bench")).expect("verify");
        verify_single += tv.elapsed();
        single_bytes += proof.to_bytes().len();
    }
    let t_single = t0.elapsed() - verify_single;

    let t1 = Instant::now();
    let (ca, sa) = commit(&pair_single, &tables[0], &mut rng);
    let (cb, sb) = commit(&pair_single, &tables[1], &mut rng);
    let proof = open_pair(&pair, sa, sb, [&claims[0], &claims[1]], &mut Transcript::new(b"bench")).expect("open_pair");
    let t_pair = t1.elapsed();
    let tv = Instant::now();
    verify_pair(&pair, [&ca, &cb], [&claims[0], &claims[1]], &proof, &mut Transcript::new(b"bench")).expect("verify_pair");
    let verify_pair_t = tv.elapsed();
    let pair_bytes = proof.to_bytes().len();
    println!(
        "n={n} {regime:?}: two singles {single_bytes} bytes (commit+open {t_single:?}, verify {verify_single:?}); pair {pair_bytes} bytes (commit+open {t_pair:?}, verify {verify_pair_t:?}); pair/two = {:.3}",
        pair_bytes as f64 / single_bytes as f64
    );
}
