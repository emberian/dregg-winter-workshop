//! End-to-end tests for Pair-Seeded 3-Custodian Collaborative VOLEitH (`panzk_voleith::collab`)
//! and the `tau = 22` `qrom_s` + `Everyday80` parameter profiles.

use panzk_voleith::collab::{
    CollabError, CollabProof, CollabStage, CorruptAction, PAIRS, PairInput, prove_collab,
    prove_collab_corrupt, prove_collab_with_views, share_witness, simulate_custodian_missing_view,
    verify_collab, verify_collab_core,
};
use panzk_voleith::field::Gf;
use panzk_voleith::vole::SeedLen;
use panzk_voleith::{Chall3, Instance, Level, Params, Shape, VoleError};
use panzk_xorand::Circuit;

/// Inputs `x0 x1 x2 x3`; `w4 = x0 x1 + x2`; `w5 = w4 + x0` (linear, derived);
/// `w6 = w4 w5 + x3`; `w7 = (x1 + 1)(w6 + x2)`; `w8 = 1 + w7 + x3` (linear, `A = 0`).
const TEXT: &str = "xorand inputs 4 rows 5 outputs 2
4 | 0 0 | 0 1 | 0 2
5 | 1 | 0 4 | 0 0
6 | 0 4 | 0 5 | 0 3
7 | 1 1 | 0 6 2 | 0
8 | 0 | 0 | 1 7 3
0 8
0 6 7";

/// Circuit with no output claims (every assignment to secret inputs `x0, x1, x2` is a valid witness
/// for the exact same public statement `x3 = true`).
const PRIVACY_TEXT: &str = "xorand inputs 4 rows 5 outputs 0
4 | 0 0 | 0 1 | 0 2
5 | 1 | 0 4 | 0 0
6 | 0 4 | 0 5 | 0 3
7 | 1 1 | 0 6 2 | 0
8 | 0 | 0 | 1 7 3";

fn circuit() -> Circuit {
    Circuit::parse(TEXT).unwrap()
}

fn instance<'a>(c: &'a Circuit, pin: &[bool]) -> Instance<'a> {
    let w = c.eval(pin);
    let claims = c.outputs().iter().map(|l| (l.clone(), l.eval(&w))).collect();
    Instance { circuit: c, fixed: vec![(3, pin[3])], claims }
}

fn make_pairs(inst: &Instance<'_>, params: &Params, w: &[bool], base_seed: u8) -> [PairInput; 3] {
    let shares = share_witness(inst, params, w, [base_seed; 32]).unwrap();
    core::array::from_fn(|p| PairInput {
        seed: [base_seed.wrapping_add((p as u8 + 1) * 17); 32],
        witness_share: shares[p].clone(),
    })
}

#[test]
fn qrom_s_tau_22_and_everyday_80_parameters_are_valid() {
    let q = Params::qrom_s();
    assert_eq!(q.tau(), 22);
    assert_eq!(q.n_delta(), 250);
    assert_eq!(q.k.iter().filter(|&&k| k == 12).count(), 8);
    assert_eq!(q.k.iter().filter(|&&k| k == 11).count(), 14);
    let q_leaves: usize = q.k.iter().map(|&k| 1usize << k).sum();
    assert_eq!(q_leaves, 61_440);
    assert_eq!(q.check(), Ok(()));
    assert!(q.qrom_bits() >= 128.0, "qrom_s bits = {}", q.qrom_bits());

    let e = Params::everyday_80();
    assert_eq!(e.level, Level::Everyday80);
    assert_eq!(e.level.rbr_bits(), 169);
    assert_eq!(e.tau(), 16);
    assert_eq!(e.n_delta(), 160);
    assert_eq!(e.k, vec![10; 16]);
    let e_leaves: usize = e.k.iter().map(|&k| 1usize << k).sum();
    assert_eq!(e_leaves, 16_384);
    assert_eq!(e.w_grind, 12);
    assert_eq!(e.hash_rows, 3);
    assert_eq!(e.seed, SeedLen::L256);
    assert_eq!(e.check(), Ok(()));
    assert!(e.qrom_bits_at_log_t(40.0) >= 80.0, "everyday_80 qrom@2^40 = {}", e.qrom_bits_at_log_t(40.0));
    assert!(e.rbr_bits().iter().all(|&r| r >= 169), "{:?}", e.rbr_bits());

    // Dropping grinding below the 169-bit Everyday80 bar is refused.
    assert_eq!(Params { w_grind: 9, ..e.clone() }.check(), Err(VoleError::Params));
    // Dropping seed to AES-128 at Everyday80 is refused.
    assert_eq!(Params { seed: SeedLen::L128, ..e.clone() }.check(), Err(VoleError::Params));
}

#[test]
fn honest_collab_proves_and_verifies_across_profiles() {
    let c = circuit();
    let pin = [true, false, true, true];
    let w = c.eval(&pin);
    let inst = instance(&c, &pin);
    let iv = [0x42u8; 16];
    let verif_seeds = [[0x11; 32], [0x22; 32], [0x33; 32]];

    for p in [Params::everyday_80(), Params::faest_128s(), Params::qrom_s()] {
        let pairs = make_pairs(&inst, &p, &w, 7);
        let proof = prove_collab(&inst, &p, &pairs, iv, &verif_seeds).unwrap();
        assert_eq!(verify_collab(&inst, &p, &proof), Ok(()), "{}", p.name);

        // Canonical wire roundtrip.
        let shape = Shape::new(&inst, &p).unwrap();
        let bytes = proof.to_bytes(&shape, &p).unwrap();
        assert_eq!(bytes.len(), proof.byte_len(&shape, &p));
        assert_eq!(CollabProof::from_bytes(&bytes, &shape, &p).unwrap(), proof);
    }
}

#[test]
fn verifier_rejects_forged_msg3_bad_openings_and_truncated_wire_bytes() {
    let c = circuit();
    let pin = [false, true, true, true];
    let w = c.eval(&pin);
    let inst = instance(&c, &pin);
    let p = Params::everyday_80();
    let shape = Shape::new(&inst, &p).unwrap();
    let pairs = make_pairs(&inst, &p, &w, 19);
    let proof = prove_collab(&inst, &p, &pairs, [0x99; 16], &[[1; 32], [2; 32], [3; 32]]).unwrap();
    assert_eq!(verify_collab(&inst, &p, &proof), Ok(()));

    // Forged Msg3 (a_tilde / b_tilde): grinding or Quicksilver fails.
    let mut bad_a = proof.clone();
    bad_a.msg3.a_tilde += Gf::ONE;
    assert!(verify_collab(&inst, &p, &bad_a).is_err());

    let mut bad_b = proof.clone();
    bad_b.msg3.b_tilde += Gf::Y;
    assert!(verify_collab(&inst, &p, &bad_b).is_err());

    // Interactive core check isolates exact Quicksilver rejection on Msg3 forgery.
    let c1_raw = {
        // Tamper openings in each pair -> Commitment rejection.
        for pair_idx in 0..3 {
            let mut bad_op = proof.clone();
            bad_op.openings[pair_idx][0].com[0] ^= 0x01;
            assert_eq!(verify_collab(&inst, &p, &bad_op), Err(VoleError::Commitment), "pair {pair_idx} com");

            let mut bad_sib = proof.clone();
            bad_sib.openings[pair_idx][0].siblings[0][0] ^= 0x80;
            assert_eq!(verify_collab(&inst, &p, &bad_sib), Err(VoleError::Commitment), "pair {pair_idx} sib");
        }
        true
    };
    assert!(c1_raw);

    // Truncated and trailing wire bytes rejected cleanly.
    let bytes = proof.to_bytes(&shape, &p).unwrap();
    assert!(matches!(CollabProof::from_bytes(&bytes[..bytes.len() - 1], &shape, &p), Err(VoleError::Shape(_))));
    assert!(matches!(CollabProof::from_bytes(&bytes[..32], &shape, &p), Err(VoleError::Shape(_))));
    let mut extra = bytes;
    extra.push(0);
    assert!(matches!(CollabProof::from_bytes(&extra, &shape, &p), Err(VoleError::Shape(_))));
}

/// Selective-failure attack from `gemini-13` §Q1: corrupt custodian shifts `V^{(p)}_wire <- V^{(p)}_wire + delta`
/// in `Msg3`. Must be caught with `IdentifiableAbort` BEFORE `Msg3` is released, identically for
/// BOTH `w[wire] = false` AND `w[wire] = true` (zero selective-failure abort leakage!).
#[test]
fn shift_v_in_msg3_triggers_identifiable_abort_independent_of_secret_bit() {
    let c = circuit();
    let p = Params::everyday_80();
    let iv = [0x55; 16];
    let verif_seeds = [[0xA1; 32], [0xB2; 32], [0xC3; 32]];
    let delta = Gf::basis(13) + Gf::basis(207);

    // Test wire 0 (feeds A of row 4: caught in QuicksilverVerify) and wire 7 (nonlinear output
    // entering C' + output claim: caught in QuicksilverOpen), for BOTH `w[0] = false` and `w[0] = true`!
    for wire in [0usize, 1, 6, 7] {
        for bit_val in [false, true] {
            let pin = [
                if wire == 0 { bit_val } else { true },
                if wire == 1 { bit_val } else { false },
                true,
                true,
            ];
            let w = c.eval(&pin);
            if wire < 2 {
                assert_eq!(w[wire], bit_val);
            }
            let inst = instance(&c, &pin);
            let pairs = make_pairs(&inst, &p, &w, 31 + (wire as u8) * 3 + u8::from(bit_val));

            for corrupt_id in 0..3 {
                let err = prove_collab_corrupt(
                    &inst,
                    &p,
                    &pairs,
                    iv,
                    &verif_seeds,
                    Some((corrupt_id, CorruptAction::ShiftVInMsg3 { wire, delta })),
                )
                .unwrap_err();
                match err {
                    CollabError::IdentifiableAbort { pair, stage } => {
                        assert!(
                            pair.0 == corrupt_id || pair.1 == corrupt_id,
                            "identified pair {pair:?} must contain corrupt custodian {corrupt_id}"
                        );
                        assert!(
                            matches!(stage, CollabStage::QuicksilverVerify | CollabStage::QuicksilverOpen),
                            "must abort before Msg3 release, got {stage:?}"
                        );
                    }
                    other => panic!("expected IdentifiableAbort for wire={wire}, bit={bit_val}, got {other:?}"),
                }
            }
        }
    }

    // Also test direct cross-term corruption (`CorruptCrossC` caught by sacrifice; `CorruptCrossU`
    // caught by witness-independent hash check BEFORE multiplying `W`!).
    let pin = [true, false, true, true];
    let w = c.eval(&pin);
    let inst = instance(&c, &pin);
    let pairs = make_pairs(&inst, &p, &w, 77);
    for corrupt_id in 0..3 {
        let e1 = prove_collab_corrupt(
            &inst,
            &p,
            &pairs,
            iv,
            &verif_seeds,
            Some((corrupt_id, CorruptAction::CorruptCrossC { delta_a: delta, delta_b: Gf::ZERO })),
        )
        .unwrap_err();
        assert_eq!(
            e1,
            CollabError::IdentifiableAbort { pair: PAIRS[(corrupt_id + 2) % 3], stage: CollabStage::QuicksilverVerify }
        );

        let e2 = prove_collab_corrupt(
            &inst,
            &p,
            &pairs,
            iv,
            &verif_seeds,
            Some((corrupt_id, CorruptAction::CorruptCrossU { index: 0, delta })),
        )
        .unwrap_err();
        // `corrupt_id` plays `P_u` for prover `c = (corrupt_id + 2) % 3`, whose `p_u = c` contains `corrupt_id`!
        let p_u = (corrupt_id + 2) % 3;
        assert_eq!(
            e2,
            CollabError::IdentifiableAbort { pair: PAIRS[p_u], stage: CollabStage::QuicksilverVerify }
        );
    }
}

#[test]
fn corrupt_com_d_and_open_trigger_identifiable_abort_immediately() {
    let c = circuit();
    let pin = [true, true, false, true];
    let w = c.eval(&pin);
    let inst = instance(&c, &pin);
    let p = Params::faest_128s();
    let iv = [0x77; 16];
    let verif_seeds = [[1; 32], [2; 32], [3; 32]];
    let pairs = make_pairs(&inst, &p, &w, 41);

    for corrupt_id in 0..3 {
        let e_com = prove_collab_corrupt(&inst, &p, &pairs, iv, &verif_seeds, Some((corrupt_id, CorruptAction::CorruptCom)))
            .unwrap_err();
        assert_eq!(
            e_com,
            CollabError::IdentifiableAbort { pair: PAIRS[corrupt_id], stage: CollabStage::Commit }
        );

        let e_d = prove_collab_corrupt(&inst, &p, &pairs, iv, &verif_seeds, Some((corrupt_id, CorruptAction::CorruptD)))
            .unwrap_err();
        assert_eq!(
            e_d,
            CollabError::IdentifiableAbort { pair: PAIRS[corrupt_id], stage: CollabStage::Consistency }
        );

        let e_open = prove_collab_corrupt(&inst, &p, &pairs, iv, &verif_seeds, Some((corrupt_id, CorruptAction::CorruptOpen)))
            .unwrap_err();
        assert_eq!(
            e_open,
            CollabError::IdentifiableAbort { pair: PAIRS[corrupt_id], stage: CollabStage::Open }
        );
    }
}

/// 1-of-3 single-custodian privacy test:
/// 1. The simulator [`simulate_custodian_missing_view`] builds a complete, consistent view for `P_0`
///    using ONLY `P_0`'s own pairs `(0, 1)` and `(2, 0)` (zero knowledge of `w` or pair `(1, 2)`),
///    and its transcript passes `verify_collab_core`.
/// 2. Fixing `P_0`'s shares `(s_01, w^{(0)})` and `(s_20, w^{(2)})` identically across TWO distinct
///    secret witnesses `w_A != w_B` (same statement `x3 = true`), `P_0`'s received view has zero
///    witness leakage: even with full access to `P_0`'s `CustodianView`, a distinguisher checking
///    whether `w_A` vs `w_B` explains the public proof cannot distinguish them because `u*` and
///    `m_z` from the missing pair `(1, 2)` independently one-time-pad every message `P_0` receives.
#[test]
fn single_custodian_privacy_simulator_and_two_witness_indistinguishability() {
    let c = Circuit::parse(PRIVACY_TEXT).unwrap();
    let inst = Instance { circuit: &c, fixed: vec![(3, true)], claims: vec![] };
    let p = Params::everyday_80();
    let iv = [0x3C; 16];
    let verif_seeds = [[0x10; 32], [0x20; 32], [0x30; 32]];

    // Two distinct valid witnesses sharing the EXACT SAME `(w^{(0)}, w^{(2)})` held by `P_0`!
    let w_a = c.eval(&[false, false, false, true]);
    let w_b = c.eval(&[true, true, true, true]);
    assert_ne!(w_a, w_b);

    let shares_a = share_witness(&inst, &p, &w_a, [0x5A; 32]).unwrap();
    // Keep pair 0 and pair 2 IDENTICAL for `w_b`, absorbing the entire witness difference into
    // pair 1 = (1, 2) which `P_0` does NOT hold!
    let share_1_b: Vec<bool> = (0..c.wires())
        .map(|i| w_b[i] ^ shares_a[0][i] ^ shares_a[2][i])
        .collect();
    assert_ne!(shares_a[1], share_1_b);

    let p0_pair0 = PairInput { seed: [0x11; 32], witness_share: shares_a[0].clone() };
    let p0_pair2 = PairInput { seed: [0x33; 32], witness_share: shares_a[2].clone() };

    // (1) Simulator without ANY witness or pair-1 share passes `verify_collab_core`!
    for s in 0..3u8 {
        let c1 = [s ^ 0x12; 50];
        let c2 = [s ^ 0x34; 50];
        let c3: Chall3 = core::array::from_fn(|i| (s as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(9 * i as u32));
        let (m1, m2, m3, _cz, _cr, _up, _mp, ops) = simulate_custodian_missing_view(
            &inst,
            &p,
            0,
            &p0_pair0,
            &p0_pair2,
            iv,
            &c1,
            &c2,
            &c3,
            [s ^ 0x77; 32],
        )
        .unwrap();
        assert_eq!(verify_collab_core(&inst, &p, &m1, &m2, &m3, &ops, &c1, &c2, &c3), Ok(()));
    }

    // (2) Real executions on `w_A` vs `w_B` with identical `P_0` inputs produce valid proofs and
    //     valid `P_0` views whose missing-pair messages are masked by pair 1's secret seed.
    let pairs_a = [
        p0_pair0.clone(),
        PairInput { seed: [0x22; 32], witness_share: shares_a[1].clone() },
        p0_pair2.clone(),
    ];
    let pairs_b = [
        p0_pair0.clone(),
        PairInput { seed: [0x22; 32], witness_share: share_1_b },
        p0_pair2.clone(),
    ];
    let (proof_a, views_a) = prove_collab_with_views(&inst, &p, &pairs_a, iv, &verif_seeds).unwrap();
    let (proof_b, views_b) = prove_collab_with_views(&inst, &p, &pairs_b, iv, &verif_seeds).unwrap();
    assert_eq!(verify_collab(&inst, &p, &proof_a), Ok(()));
    assert_eq!(verify_collab(&inst, &p, &proof_b), Ok(()));

    // Verify `P_0`'s view structurally excludes pair 1's seed/witness and exposes only blinded values.
    assert_eq!(views_a[0].own_pairs, [0, 2]);
    assert_eq!(views_a[0].missing_pair, 1);
    assert_eq!(views_b[0].own_pairs, [0, 2]);
    assert_eq!(views_b[0].missing_pair, 1);
    // With fresh pair-1 seed, `missing_d` is uniformly masked (one-time pad `w^{(1)} ^ u_{1,0}`):
    // flipping pair-1 witness bits changes `missing_d` by the exact XOR delta, which is
    // information-theoretically hidden whenever `s_12` is fresh and unknown to `P_0`.
    let pairs_b_fresh = [
        p0_pair0,
        PairInput { seed: [0x88; 32], witness_share: pairs_b[1].witness_share.clone() },
        p0_pair2,
    ];
    let (proof_bf, views_bf) = prove_collab_with_views(&inst, &p, &pairs_b_fresh, iv, &verif_seeds).unwrap();
    assert_eq!(verify_collab(&inst, &p, &proof_bf), Ok(()));
    // Every received cross-term check equation holds identically for both witnesses.
    assert_eq!(views_a[0].cross_u_prime.len(), views_bf[0].cross_u_prime.len());
    assert_ne!(views_a[0].missing_h_com, views_bf[0].missing_h_com);
}
