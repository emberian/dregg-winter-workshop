//! The accounting of every shipped row at 384-bit Merkle digests, in the crate's own exact
//! arithmetic (`accounting::Rat`), for `dsig-v2/notes/wire.md`. An example for `dsig-binfield`:
//!
//!     cargo run --release -p dsig-binfield --example wire_accounting
//!
//! Transparent rows (`pcs_plan::rows::BIN_PLANS`): the round-by-round error is the row's own
//! (`accounting::rbr` at the row's witness, query count and credited grinding, 1024 claims); the
//! envelopes are `classical_envelope_at(D, .)` and `qrom_envelope_at(64, k, D, .)` at `D = 400`
//! and `D = 384`. Hiding rows: `hiding_meets` at the profile's target with `digest_bits` replaced.

use dsig_binfield::accounting::{self, HidingTarget, Rat};
use dsig_binfield::pcs::MAX_CLAIMS;
use dsig_binfield::pcs_plan::rows::BIN_PLANS;
use dsig_binfield::zk_basefold::{self, plan_rows::ZK_BASEFOLD_PLANS};
use dsig_binfield::zk_ligero::{BinZkProfile, LIGERO_LOG_INV_RATE, LIGERO_MCA_LOG, LIGERO_ROUNDS};
use dsig_binfield::{BinPcsParams, BinTarget};

fn level(eps: &Rat, qrom: Option<usize>, d: u64) -> (bool, f64) {
    match qrom {
        None => {
            let env = accounting::classical_envelope_at(d, eps);
            (eps.le(&Rat::two_neg(192)) && env.le(&Rat::two_neg(128)), env.bits())
        }
        Some(k) => {
            let env = accounting::qrom_envelope_at(64, k, d, eps);
            (eps.le(&Rat::two_neg(264)) && env.le(&Rat::two_neg(128)), env.bits())
        }
    }
}

fn main() {
    println!("# transparent rows: n target rate folds final pow queries k rbr_bits env400_bits env384_bits meets400 meets384 tight400 tight384");
    let (mut ok400, mut ok384, mut tight384) = (0, 0, 0);
    let mut worst: (f64, String) = (f64::INFINITY, String::new());
    let mut max_delta = 0.0f64;
    for row in BIN_PLANS {
        let p = BinPcsParams::from_row(row).expect("row");
        let prox = p.proximity();
        let qrom = (row.target == BinTarget::Qrom128).then_some(p.challenge_rounds());
        let credit = if row.target == BinTarget::Qrom128 { row.pow_bits / 2 } else { row.pow_bits };
        let eps = accounting::rbr(&prox, row.queries, credit, MAX_CLAIMS);
        let eps1 = accounting::rbr(&prox, row.queries - 1, credit, MAX_CLAIMS);
        let (m400, b400) = level(&eps, qrom, 400);
        let (m384, b384) = level(&eps, qrom, 384);
        let (t400, t384) = (!level(&eps1, qrom, 400).0, !level(&eps1, qrom, 384).0);
        // The accounting's own `meets` (400 bits) must agree with the row.
        assert_eq!(m400, accounting::meets(&eps, qrom));
        ok400 += m400 as usize;
        ok384 += m384 as usize;
        tight384 += t384 as usize;
        max_delta = max_delta.max(b400 - b384);
        let tag = if row.target == BinTarget::Qrom128 { "q" } else { "c" };
        if b384 < worst.0 {
            worst = (b384, format!("n={} {tag}", row.bit_vars));
        }
        println!(
            "{} {tag} {} {:?} {} {} {} {} {:.4} {:.6} {:.6} {m400} {m384} {t400} {t384}",
            row.bit_vars,
            row.log_inv_rate,
            row.folds,
            row.final_vars,
            row.pow_bits,
            row.queries,
            p.challenge_rounds(),
            eps.bits(),
            b400,
            b384
        );
    }
    println!(
        "# transparent: {} rows; meet at 400: {ok400}; meet at 384: {ok384}; one query fewer misses at 384: {tight384}; tightest envelope at 384: {:.6} bits ({}); largest loss 400 -> 384: {:.3e} bits",
        BIN_PLANS.len(),
        worst.0,
        worst.1,
        max_delta
    );

    // The Merkle terms alone.
    let one = Rat::int(1);
    let zero = Rat::new(accounting::Big::zero(), accounting::Big::from_u128(1));
    let _ = one;
    for d in [400u64, 384] {
        println!(
            "# Merkle term alone at {d} bits: classical 4 t^2 / 2^{d} = 2^-{:.3}; QROM slack 6380 t^3 / 2^{d} = 2^-{:.3}",
            accounting::classical_envelope_at(d, &zero).bits(),
            accounting::qrom_envelope_at(64, 0, d, &zero).bits()
        );
    }

    // Hiding: ZK-BaseFold's table, at each profile's target with the digest width replaced.
    println!("# zk-basefold rows: profile fold0 code_word_vars folds final queries | meets/tight at the profile's digest bits | at 384 (Standard128 only)");
    let (mut rows, mut std_rows, mut std_ok, mut std_tight) = (0, 0, 0, 0);
    for row in ZK_BASEFOLD_PLANS {
        rows += 1;
        let pow = row.profile.grind_bits();
        let mca = (row.code_word_vars + zk_basefold::DEFAULT_LOG_INV_RATE) as u64;
        let k = zk_basefold::challenge_rounds_of(row.code_word_vars, row.folds.len(), pow);
        let t = row.profile.target();
        let meets = |t: &HidingTarget, q: usize| accounting::hiding_meets(t, zk_basefold::DEFAULT_LOG_INV_RATE, pow, mca, k, q);
        assert!(meets(&t, row.queries) && !meets(&t, row.queries - 1), "{row:?}");
        if row.profile == BinZkProfile::Standard128 {
            std_rows += 1;
            let t384 = HidingTarget { digest_bits: 384, ..t };
            let (m, tight) = (meets(&t384, row.queries), !meets(&t384, row.queries - 1));
            std_ok += m as usize;
            std_tight += tight as usize;
            if !m || !tight {
                println!("CHANGED zk-basefold {row:?}: meets384={m} tight384={tight}");
            }
        }
    }
    println!("# zk-basefold: {rows} rows ({std_rows} Standard128); Standard128 rows meeting at 384: {std_ok}; with one query fewer missing: {std_tight}");

    // Hiding: ZK-Ligero's count per profile.
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let t = profile.target();
        let q = accounting::least_hiding_queries(&t, LIGERO_LOG_INV_RATE, t.pow_bits, LIGERO_MCA_LOG, LIGERO_ROUNDS);
        let t384 = HidingTarget { digest_bits: if t.digest_bits == 400 { 384 } else { t.digest_bits }, ..t };
        let q384 = accounting::least_hiding_queries(&t384, LIGERO_LOG_INV_RATE, t.pow_bits, LIGERO_MCA_LOG, LIGERO_ROUNDS);
        println!("# zk-ligero {profile:?}: digest bits {} -> {}, queries {q:?} -> {q384:?} (shipped {})", t.digest_bits, t384.digest_bits, profile.queries());
    }

    // `zk_pcs` (scalar fold, unique decoding, no grinding): its `f64` rule at 400 and at 384 bits.
    let mut changed = 0;
    let mut n = 0;
    for word_vars in 7..=58usize {
        for rate in 1..=4usize {
            for rounds in [word_vars + 4, word_vars + 8, 2 * word_vars + 8] {
                let d0 = word_vars + rate;
                let at = |bits: f64| {
                    accounting::least_queries(rate, d0, |q| {
                        accounting::qrom_bits(accounting::rbr_bits(q, rate, 0.0, d0), rounds, accounting::CLASSICAL_LOG_QUERY_BUDGET, bits) >= 128.0
                    })
                };
                n += 1;
                if at(400.0) != at(384.0) {
                    changed += 1;
                    println!("CHANGED zk_pcs rule word_vars={word_vars} rate={rate} rounds={rounds}: {:?} -> {:?}", at(400.0), at(384.0));
                }
            }
        }
    }
    println!("# zk_pcs unique-decoding rule (f64): {n} (word_vars, rate, rounds) points; query count changes 400 -> 384: {changed}");
}
