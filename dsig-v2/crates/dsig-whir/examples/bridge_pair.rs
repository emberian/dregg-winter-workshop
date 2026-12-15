//! Compare native opening strategies for the two bridge tables.
//! Fixed test randomness. This checks MLE openings only, not a bridge proof.
use dsig_field::{Fp, Transcript, poly::mle_eval_base, rng::XofRng};
use dsig_whir::{
    SecurityTier, WhirParams, commit, open,
    pair::{PairParams, open_pair, verify_pair},
    verify,
};
use std::time::Instant;
fn main() {
    let mut rng = XofRng::from_seed([33; 32]);
    let tier = match std::env::args().nth(1).as_deref() {
        None | Some("Standard128") => SecurityTier::Standard128,
        Some("Everyday80") => SecurityTier::Everyday80,
        _ => panic!("expected Standard128 or Everyday80"),
    };
    // Capacity only. Pack a contiguous synthetic prefix. A real slab must
    // respect the six inactive words and prove digit range and extraction.
    let packed = std::env::args().nth(2).is_some_and(|s| s == "packed");
    let sizes = if packed {
        [(18, 146080), (14, 11110)]
    } else {
        [(20, 584320), (15, 31684)]
    };
    let schedule =
        PairParams::staggered_with_grinding_for_tier(sizes[0].0, sizes[1].0, None, 20, tier)
            .unwrap();
    assert!(schedule.schedule.qrom_bits >= tier.config_target_bits());
    println!(
        "tier={tier:?} rbr={:.3} pair_qrom_at_tier_budget={:.3}",
        schedule.schedule.rbr_bits,
        dsig_whir::schedule::qrom_bits(
            schedule.schedule.rbr_bits,
            schedule.schedule.challenge_rounds,
            tier.log_quantum_queries()
        )
    );
    let tx = || Transcript::new(b"bridge-capacity");
    let mut inputs = vec![];
    let mut separate = 0;
    for (n, active) in sizes {
        let mut bits = vec![Fp::ZERO; 1 << n];
        for (i, b) in bits[..active].iter_mut().enumerate() {
            let width = match n {
                18 => 4,
                14 if i >= 823 => 3,
                _ => 1,
            };
            let v = rng.next_u64() & ((1 << width) - 1);
            for _ in 0..v {
                *b += Fp::ONE;
            }
        }
        let r: Vec<_> = (0..n).map(|_| rng.ext5()).collect();
        let v = mle_eval_base(&bits, &r);
        let claims = [(r, v)];
        let params = WhirParams::with_plan_domains_grinding(
            dsig_whir::Config {
                num_vars: n,
                fold: dsig_whir::schedule::DEFAULT_FOLD,
                regime: dsig_whir::Regime::JohnsonLinear,
                target_bits: tier.config_target_bits(),
                zk: true,
            },
            match n {
                20 => vec![24, 23, 22, 21, 20],
                18 => vec![22, 21, 20, 19],
                15 => vec![19, 18, 17],
                _ => vec![18, 17, 16],
            },
            match n {
                20 => vec![5, 3, 3, 2, 3],
                18 => vec![5, 3, 3, 3],
                15 => vec![5, 3, 3],
                _ => vec![5, 3, 2],
            },
            20,
        )
        .unwrap();
        assert!(params.schedule.qrom_bits >= tier.config_target_bits());
        let t = Instant::now();
        let (c, state) = commit(&params, &bits, &mut rng);
        let proof = open(&params, state, &claims, &mut tx()).unwrap();
        let prove = t.elapsed();
        let t = Instant::now();
        verify(&params, &c, &claims, &proof, &mut tx()).unwrap();
        let check = t.elapsed();
        let bytes = proof.to_bytes().len() + c.to_bytes().len();
        println!(
            "n={n} bytes={bytes} prove={prove:?} verify={check:?} qrom_at_2pow64={:.3}",
            params.schedule.qrom_bits
        );
        separate += bytes;
        inputs.push((bits, claims));
    }
    let [(a, ca), (b, cb)] = &inputs[..] else {
        unreachable!()
    };
    let t = Instant::now();
    let (c0, s0) = commit(&schedule.single(), a, &mut rng);
    let (c1, s1) = commit(&schedule.b_single(), b, &mut rng);
    let proof = open_pair(&schedule, s0, s1, [ca, cb], &mut tx()).unwrap();
    let prove = t.elapsed();
    let t = Instant::now();
    verify_pair(&schedule, [&c0, &c1], [ca, cb], &proof, &mut tx()).unwrap();
    let check = t.elapsed();
    let bytes = proof.to_bytes().len() + c0.to_bytes().len() + c1.to_bytes().len();
    println!(
        "separate={separate} paired={bytes} prove={prove:?} verify={check:?} qrom_at_2pow64={:.3}",
        schedule.schedule.qrom_bits
    );
    let paths: usize = proof
        .opening0
        .iter()
        .map(|o| o.siblings.len())
        .sum::<usize>()
        + proof
            .prefix_rounds
            .iter()
            .chain(&proof.rounds)
            .map(|r| r.opening.siblings.len())
            .sum::<usize>();
    println!(
        "paired path bytes={} initial path bytes={:?}",
        50 * paths,
        proof.opening0.each_ref().map(|o| 50 * o.siblings.len())
    );
    let mut wrong = cb.clone();
    wrong[0].1 += dsig_field::Ext5::ONE;
    assert!(verify_pair(&schedule, [&c0, &c1], [ca, &wrong], &proof, &mut tx()).is_err());
}
