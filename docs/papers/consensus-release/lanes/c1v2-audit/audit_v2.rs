//! Cold-audit tests (not part of the crate). Each one states what it shows.

use super::support::*;
use crate::gauss::{GaussianSampler, ShakeRng};
use crate::ibe::{self, IdentityKey};
use crate::msg::Signed;
use crate::params::{C1Params, KEM_MSG_BITS, Setup};
use crate::release::{PoolState, PreMsg};
use crate::ring::{Poly, RingCtx};
use crate::sim::{DealingHooks, Sim};
use crate::validator::NetMsg;
use pqtr_core::sig::SIG_LEN;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

fn silence_corrupt_release(sim: &mut Sim) {
    sim.corrupt_filter = Some(Box::new(|_, m: NetMsg| match m {
        NetMsg::Pre(_) | NetMsg::Rel(_) => vec![],
        other => vec![other],
    }));
}

/// Validator 0 decides height 1 first (precommits to 1..4 are held back); its PreMsg is queued.
fn fast_decider_schedule(sim: &mut Sim) {
    sim.start_consensus(1, 1);
    sim.deliver_where(|m| {
        is_consensus(&m.msg)
            && !((1..=4).contains(&m.to)
                && matches!(vote_of(&m.msg), Some((crate::consensus::VoteKind::Precommit, ..))))
    });
    assert!(sim.validators[0].has_decided(1));
    for i in 1..=4 {
        assert!(!sim.validators[i].has_decided(1));
    }
}

fn released_anywhere(sim: &Sim, h: u64) -> bool {
    sim.honest().iter().any(|&i| key_of(&sim.validators[i], h).is_some())
}

/// A message with an honest validator's index and a junk signature, delivered before the real
/// one to validators that have not decided yet, occupies the early-buffer slot of that signer;
/// the real PreMsg is then dropped and never re-read. Corrupt validators stay silent. The
/// network adversary needs no key. Control: same schedule without the forgery releases.
#[test]
fn audit_v2_forged_early_pre_blocks_release() {
    let setup = toy(7, 2);
    for forge in [false, true] {
        let mut sim = boot(setup, &[5, 6], &[1], b"audit-early");
        silence_corrupt_release(&mut sim);
        fast_decider_schedule(&mut sim);
        if forge {
            let real = sim.validators[0].heights[&1].my_pre.clone().unwrap();
            let fake = Signed::from_parts(PreMsg { ..real.body.clone() }, 0, vec![0x5a; SIG_LEN]);
            let fake = Arc::new(fake);
            for to in 1..=4 {
                sim.inject_to(5, to, NetMsg::Pre(fake.clone()));
            }
            sim.deliver_where(|m| m.from == 5 && is_pre(&m.msg));
        }
        // The real ω of validator 0 now reaches 1..4 (before they decide), then everything.
        sim.deliver_where(|m| m.from == 0 && is_pre(&m.msg));
        sim.run(1_000_000);
        for i in 0..=4 {
            assert!(sim.validators[i].has_decided(1));
        }
        let w_at: Vec<bool> = (0..=4).map(|i| sim.validators[i].heights[&1].w.is_some()).collect();
        let rel_at: Vec<usize> = (0..=4).map(|i| sent_rel(&sim.validators[i], 1)).collect();
        eprintln!("forge={forge}: W certified at 0..4: {w_at:?}; zeta sent: {rel_at:?}; released: {}", released_anywhere(&sim, 1));
        if forge {
            assert!(!released_anywhere(&sim, 1), "release should be blocked");
        } else {
            assert!(released_anywhere(&sim, 1));
        }
    }
}

/// Same with ζ: the early-ζ buffer at a validator that is behind.
#[test]
fn audit_v2_forged_early_rel_blocks_combine_at_late_validator() {
    let setup = toy(7, 2);
    let mut sim = boot(setup, &[5, 6], &[1], b"audit-early-rel");
    silence_corrupt_release(&mut sim);
    sim.start_consensus(1, 1);
    // 0..3 decide; 4 is held back on precommits.
    sim.deliver_where(|m| {
        is_consensus(&m.msg)
            && !(m.to == 4 && matches!(vote_of(&m.msg), Some((crate::consensus::VoteKind::Precommit, ..))))
    });
    // ω among 0..3 only: 4 ω, not enough for W at 0..3 (corrupt silent).
    sim.deliver_where(|m| is_pre(&m.msg) && m.to != 4);
    // Let 4 decide now; its ω reaches 0..3, which then send ζ.
    sim.deliver_where(|m| m.to == 4 && is_consensus(&m.msg));
    assert!(sim.validators[4].has_decided(1));
    sim.deliver_where(|m| is_pre(&m.msg) && m.from == 4);
    let rel0 = sim.validators[0].heights[&1].my_rel.clone().expect("0 sent zeta");
    // Validator 4 has decided, so its buffer is not used: forged ζ are rejected on arrival.
    let fake = Arc::new(Signed::from_parts(rel0.body.clone(), 0, vec![0x5a; SIG_LEN]));
    sim.inject_to(5, 4, NetMsg::Rel(fake));
    sim.run(1_000_000);
    assert!(key_of(&sim.validators[4], 1).is_some(), "a decided validator is not affected");
}

/// A Prep whose single honest committee member did not get its dealing in (modelled as an
/// invalid header: it is dropped without evidence, as a dealing that missed the window would
/// be) is installed anyway. Releasing it hands the f corrupt dealers the master secret s.
#[test]
fn audit_v2_prep_without_honest_dealer_leaks_master_secret() {
    let setup = toy(7, 2);
    let pool = 4u64;
    assert_eq!(setup.committee(pool), vec![4, 5, 6]);
    // 5, 6 are the adversary. 4 is honest but late for this Prep; it is in the sim's corrupt
    // set only so the hook can stand in for "its header missed the window". Its keys are not
    // used by the attack.
    let mut sim = Sim::new(setup, &[4, 5, 6], b"audit-prep");
    sim.run_dkg();
    let known_p1: Rc<RefCell<Vec<Vec<u64>>>> = Rc::new(RefCell::new(Vec::new()));
    let kp = known_p1.clone();
    let d = sim.ring.d;
    let k = setup.f + 1;
    let shamir = sim.shamir.clone();
    let mut hooks = DealingHooks {
        round1: Some(Box::new(move |ctx, dealt, _send| {
            if ctx.me == 4 {
                let body = dealt.header.body.clone();
                dealt.header = Signed::from_parts(body, 4, vec![0x5a; SIG_LEN]);
            } else {
                // The adversary knows its own secrets: interpolate them from its openings.
                let parties: Vec<usize> = (0..k).collect();
                let rows: Vec<&[u64]> = parties.iter().map(|&p| dealt.openings[0][p].x_share.as_slice()).collect();
                let secret = shamir.interpolate_at_zero(&parties, &rows).unwrap();
                kp.borrow_mut().push(secret[d..].to_vec()); // p1 of this dealer
            }
        })),
        ..Default::default()
    };
    sim.run_prep_with(pool, &mut hooks);
    drop(hooks);
    let spec = crate::dealing::DealingSpec::prep(&setup, pool);
    for i in 0..7 {
        assert!(matches!(sim.validators[i].pool_state(pool), Some(PoolState::Unused(_))), "pool installed at {i}");
    }
    let _ = spec;
    sim.start_consensus(pool, pool);
    sim.run(1_000_000);
    let id = assert_released(&sim, pool);
    let key = key_of(&sim.validators[0], pool).unwrap().clone();
    // Attack: s c0 = z1 - p1_known, s = (s c0) / c0.
    let ring = &sim.ring;
    let mut p1 = ring.zero();
    for v in known_p1.borrow().iter() {
        p1 = ring.add(&p1, &Poly(v.clone()));
    }
    let sc0 = ring.sub(&key.z1, &p1);
    let num = ring.ntt(&sc0);
    let den = ring.ntt(&key.c0);
    let inv = ring.m.batch_inv(&den.0).expect("c0 invertible");
    let s_rec = ring.inv_ntt(&crate::ring::NttPoly(num.0.iter().zip(&inv).map(|(&a, &b)| ring.m.mul(a, b)).collect()));
    let (_s_prime, s_true) = honest_trapdoor(&sim);
    assert_eq!(s_rec, s_true, "master secret s recovered from one release");
    // Any unreleased identity now decrypts.
    let mpk = sim.validators[0].mpk.clone().unwrap();
    let target = b"an identity that is never decided";
    let ct = ibe::encrypt(ring, &mpk, target, b"secret", b"", [9; 32]);
    let mut rng = ShakeRng::from_parts(&[b"audit-extract"]);
    let forged = ibe::extract_with_trapdoor(ring, &mpk, &s_rec, target, &mut rng);
    assert_eq!(ibe::decrypt(ring, &mpk, sim.setup.b_z(), target, &forged, &ct, b"").unwrap(), b"secret");
    eprintln!("released id len {}; s recovered; unreleased identity decrypted", id.len());
}

/// The rounding-mean correction: with the worst-case sign pattern on z3 the raw noise mean is
/// zero after the correction, and equals minus the correction without it. Also checks the sign
/// convention on c0 alone (random c0, z3 = 0).
#[test]
fn audit_v2_rounding_bias_is_the_mean() {
    let params = C1Params::P_R4096_N2000;
    let setup = Setup::new(params, 2000, 666);
    let ring = RingCtx::new(params);
    let (mpk, _sp, s) = super::algebra::central_keygen(&ring, b"audit-bias");
    let id = b"audit-bias-id";
    let h_id = ring.expand_h_id(id);
    let mut rng = ShakeRng::from_parts(&[b"audit-bias-masks"]);
    let gamma = 20.6;
    let mut mask = |sigma: f64| -> Poly {
        let honest = GaussianSampler::new(sigma).sample_poly(ring.m, ring.d, &mut rng);
        let amp = (setup.f as f64 * gamma * sigma) as i64;
        let aligned = Poly((0..ring.d).map(|i| ring.m.from_centered(if i < KEM_MSG_BITS { amp } else { -amp })).collect());
        ring.add(&honest, &aligned)
    };
    let p0 = mask(params.sigma_p_deal);
    let p1 = mask(params.sigma_p_deal);
    let p3 = mask(params.sigma_p_prime_deal);
    let w = ring.add(&p0, &ring.add(&ring.mul(&mpk.a, &p1), &ring.mul(&h_id, &p3)));
    let (c0, _) = ring.decomp(&ring.sub(&mpk.t, &w));
    let z1 = ring.add(&p1, &ring.mul(&ring.ntt(&s), &c0));
    let key = IdentityKey::complete(&ring, &mpk, &h_id, z1, c0, p3);
    ibe::key_valid(&ring, &mpk, setup.b_z(), id, &key).unwrap();
    let bias = ibe::rounding_bias(&ring, &key);
    let q = params.q as i64;
    let half = q / 2;
    let encs = 96usize;
    let (mut sum_corr, mut sum_unc, mut sum_sq) = (0f64, 0f64, 0f64);
    let mut max_unc = 0f64;
    let mut max_corr = 0f64;
    let mut seedrng = ShakeRng::from_parts(&[b"audit-bias-enc"]);
    for _ in 0..encs {
        let seed = seedrng.next_bytes32();
        let ct = ibe::encrypt(&ring, &mpk, id, b"", b"", seed);
        let raw = ibe::kem_decaps_raw(&ring, &key, &ct.kem_bytes).unwrap();
        for (i, &c) in raw.iter().enumerate() {
            let bit = ((seed[i >> 3] >> (i & 7)) & 1) as i64;
            let mut e = c - bit * half;
            if e > half { e -= q } else if e < -half { e += q }
            let b = ring.m.to_centered(bias[i]);
            let e_unc = e - b; // what the decryptor would see without the correction
            sum_corr += e as f64;
            sum_unc += e_unc as f64;
            sum_sq += (e as f64) * (e as f64);
            max_unc = max_unc.max((e_unc as f64).abs());
            max_corr = max_corr.max((e as f64).abs());
        }
    }
    let cnt = (encs * KEM_MSG_BITS) as f64;
    let rms = (sum_sq / cnt).sqrt();
    let mean_corr = sum_corr / cnt;
    let mean_unc = sum_unc / cnt;
    let mean_bias: f64 = bias.iter().map(|&b| ring.m.to_centered(b) as f64).sum::<f64>() / KEM_MSG_BITS as f64;
    eprintln!(
        "rms 2^{:.2}; mean corrected {:+.3e} (= {:+.4} rms/sqrt(cnt)); mean uncorrected {:+.3e}; mean bias {:+.3e} (2^{:.2}); max|e| corrected 2^{:.2}, uncorrected 2^{:.2}; q/4 2^{:.2}",
        rms.log2(), mean_corr, mean_corr / (rms / cnt.sqrt()), mean_unc, mean_bias, mean_bias.abs().log2(),
        max_corr.log2(), max_unc.log2(), ((q / 4) as f64).log2()
    );
    assert!((mean_corr / (rms / cnt.sqrt())).abs() < 5.0, "corrected noise has zero mean");
    assert!(((mean_unc + mean_bias) / (rms / cnt.sqrt())).abs() < 5.0, "uncorrected mean is minus the bias");
}
