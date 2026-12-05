//! Fast witness, descriptor-pin, DFA-table, and anti-kleptographic PQ checks (no proving).

mod common;

use aikwua_telemetry::artifacts;
use aikwua_telemetry::batch::{DEMO_PARAMS, MAX_SAMPLES, Sample, batch_energy, batch_high_links, encode, within};
use aikwua_telemetry::pq_meter::{
    MLDSA65_DYNAMIC_PERMS, MLDSA65_STATIC_PERMS, MLDSA65_TOTAL_PERMS, batch_commit,
    co_committed_attest,
};
use aikwua_telemetry::state_chain::{
    StateChainError, TransitionWitness, build_epoch_witness,
};
use common::{Rng, TestFacility, compliant};
use dsig_field::{Fp, Transcript};
use dsig_piop::{IdealOracle, Witness, prove, verify};

fn check_witness_ideal(w: &Witness) -> Result<(), String> {
    let mut oracle = IdealOracle::new();
    let mut t_p = Transcript::new(b"aikwua-table-ideal");
    let (proof, p_claims) = prove(w, &mut oracle, &mut t_p).map_err(|e| format!("prove: {e:?}"))?;
    let mut t_v = Transcript::new(b"aikwua-table-ideal");
    let v_claims = verify(&w.public_inputs(), &proof, &mut t_v).map_err(|e| format!("verify: {e:?}"))?;
    oracle.discharge(&v_claims).map_err(|e| format!("oracle: {e:?}"))?;
    if p_claims != v_claims {
        return Err("prover/verifier claims mismatch".into());
    }
    Ok(())
}

/// Run the Lean-emitted `"delta"` transition table from `state_chain.dsig.cbor` on a sample slice.
fn run_emitted_delta(samples: &[Sample]) -> bool {
    let desc = artifacts::state_chain();
    let (_, delta) = desc.table("delta").expect("delta table");
    let col = |name: &str| -> Vec<u64> {
        let (ci, _) = delta.column(name).expect("col");
        delta.preprocessed_values(ci).expect("preprocessed").iter().map(|v| v.value()).collect()
    };
    let dst = col("dst");
    let acc = col("acc");
    let mut state = 0usize;
    let mut bytes = encode(samples);
    bytes.resize(2 * MAX_SAMPLES, 0);
    for b in bytes {
        let idx = state * 256 + b as usize;
        state = dst[idx] as usize;
    }
    // Check `acc` on the final state by looking up any transition landing in `state` or running `acc` of last step.
    let mut st = 0usize;
    let mut last_acc = 0u64;
    let mut bytes2 = encode(samples);
    bytes2.resize(2 * MAX_SAMPLES, 0);
    for b in bytes2 {
        let idx = st * 256 + b as usize;
        st = dst[idx] as usize;
        last_acc = acc[idx];
    }
    assert_eq!(st, state);
    last_acc == 1
}

#[test]
fn emitted_state_chain_descriptor_delta_matches_within_on_20000_batches() {
    let mut rng = Rng(0x2026_1202);
    // Exact boundary cases: run of 4 vs 5, power 200 vs 201.
    let hi = Sample { power: 100, link: 65 };
    let lo = Sample { power: 100, link: 64 };
    assert!(run_emitted_delta(&[hi, hi, hi, hi, lo, hi, hi, hi, hi]));
    assert!(!run_emitted_delta(&[lo, hi, hi, hi, hi, hi, lo]));
    assert!(run_emitted_delta(&[Sample { power: 200, link: 0 }]));
    assert!(!run_emitted_delta(&[Sample { power: 201, link: 0 }]));

    for i in 0..20_000usize {
        let n = 1 + (rng.below(MAX_SAMPLES as u64) as usize);
        let mut batch = if i % 2 == 0 {
            compliant(&mut rng, n)
        } else {
            (0..n)
                .map(|_| Sample {
                    power: (190 + rng.below(20)) as u8,
                    link: (60 + rng.below(15)) as u8,
                })
                .collect()
        };
        if i % 7 == 0 && n >= 5 {
            let pos = rng.below((n - 4) as u64) as usize;
            for s in &mut batch[pos..pos + 5] {
                s.link = 200;
            }
        }
        assert_eq!(
            run_emitted_delta(&batch),
            within(&DEMO_PARAMS, &batch),
            "emitted delta table disagreed with Within on batch {i}"
        );
    }
}

#[test]
fn anti_kleptographic_pq_determinism_and_static_pk_keccak_accounting() {
    assert_eq!(MLDSA65_STATIC_PERMS, 165);
    assert_eq!(MLDSA65_DYNAMIC_PERMS, 10);
    assert_eq!(MLDSA65_TOTAL_PERMS, 175);
    assert_eq!(MLDSA65_TOTAL_PERMS * 2, 35 * MLDSA65_DYNAMIC_PERMS);

    let fac = TestFacility::new(7, 1);
    let samples = compliant(&mut Rng(9), 128);
    let hnonce = fac.diode.epoch_nonce_commit(7, 1);
    let bc = batch_commit(7, 1, &samples);

    // Deterministic 2-of-2 attestation: identical inputs yield identical output (0 subliminal bits).
    let a1 = co_committed_attest(fac.key.sk, hnonce, bc, 1, 7);
    let a2 = co_committed_attest(fac.key.sk, hnonce, bc, 1, 7);
    assert_eq!(a1, a2);

    // Changing any input (host nonce, batch, epoch, or enrolled secret) changes the attestation.
    let hnonce_other = fac.diode.epoch_nonce_commit(7, 2);
    assert_ne!(a1, co_committed_attest(fac.key.sk, hnonce_other, bc, 1, 7));
    assert_ne!(a1, co_committed_attest(fac.key.sk, hnonce, bc, 2, 7));
    let other_fac = TestFacility::new(7, 2);
    assert_ne!(fac.key.pk_leaf(), other_fac.key.pk_leaf());
    assert_ne!(a1, co_committed_attest(other_fac.key.sk, hnonce, bc, 1, 7));
}

#[test]
fn multi_epoch_witness_satisfies_every_gate_pull_and_bus_and_rejects_mutations() {
    let desc = artifacts::state_chain();
    let fac = TestFacility::new(7, 3);
    let mut rng = Rng(101);
    let mut state = fac.genesis(&mut rng);
    let max_energy = 100_000u64;
    let max_high = 500u64;

    // 3 chained epochs S_0 -> S_1 -> S_2 -> S_3 all satisfy `Witness::check()`.
    let mut total_e = 0u64;
    let mut total_h = 0u64;
    let mut last_witness = None;
    for ep in 1..=3u64 {
        let samples = compliant(&mut rng, 128);
        total_e += batch_energy(&samples);
        total_h += batch_high_links(&samples);
        let tw = TransitionWitness {
            samples,
            prev_state: state.clone(),
            next_salt: rng.salt(),
            meter_key: fac.key.clone(),
            host_nonce_commit: fac.diode.epoch_nonce_commit(7, ep),
            max_total_energy: max_energy,
            max_total_high_links: max_high,
        };
        let (pub_stmt, next_state, witness) = build_epoch_witness(desc, &tw).expect("honest epoch witness");
        check_witness_ideal(&witness).expect("every poly gate, LogUp pull, and LinMem bus must hold");
        assert_eq!(pub_stmt.epoch, ep);
        assert_eq!(pub_stmt.prev_state_commit, state.commit());
        assert_eq!(pub_stmt.next_state_commit, next_state.commit());
        assert_eq!(next_state.total_energy, total_e);
        assert_eq!(next_state.total_high_links, total_h);
        state = next_state;
        last_witness = Some((witness, total_e));
    }

    // Mutating a single committed column in an otherwise valid witness breaks the PIOP relation.
    let (mut tampered, last_e) = last_witness.unwrap();
    tampered.set("epoch", "next_energy", vec![Fp::new(last_e + 1), Fp::ZERO]).unwrap();
    assert!(check_witness_ideal(&tampered).is_err(), "tampering next_energy must violate gates/buses");

    // Budget cap violation is rejected before proving.
    let samples = compliant(&mut rng, 128);
    let tight = TransitionWitness {
        samples,
        prev_state: state.clone(),
        next_salt: rng.salt(),
        meter_key: fac.key.clone(),
        host_nonce_commit: fac.diode.epoch_nonce_commit(7, 4),
        max_total_energy: state.total_energy, // strictly below next_energy
        max_total_high_links: max_high,
    };
    assert!(matches!(build_epoch_witness(desc, &tight), Err(StateChainError::BudgetExceeded(_))));

    // Envelope violations (power 201 and 5-run high link) are rejected.
    let mut over_power = compliant(&mut rng, 128);
    over_power[17] = Sample { power: 201, link: 0 };
    let tw_pow = TransitionWitness {
        samples: over_power,
        prev_state: state.clone(),
        next_salt: rng.salt(),
        meter_key: fac.key.clone(),
        host_nonce_commit: fac.diode.epoch_nonce_commit(7, 4),
        max_total_energy: max_energy * 2,
        max_total_high_links: max_high * 2,
    };
    assert!(matches!(build_epoch_witness(desc, &tw_pow), Err(StateChainError::InvalidBatch(_))));

    let mut long_run = compliant(&mut rng, 128);
    for s in &mut long_run[30..35] {
        s.link = 200;
    }
    let tw_run = TransitionWitness {
        samples: long_run,
        prev_state: state,
        next_salt: rng.salt(),
        meter_key: fac.key,
        host_nonce_commit: fac.diode.epoch_nonce_commit(7, 4),
        max_total_energy: max_energy * 2,
        max_total_high_links: max_high * 2,
    };
    assert!(matches!(build_epoch_witness(desc, &tw_run), Err(StateChainError::InvalidBatch(_))));
}
