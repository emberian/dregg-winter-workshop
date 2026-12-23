//! Fast checks of the emitted circuit and the anti-kleptographic attestation (no proving).

mod common;

use aikwua_telemetry::artifacts;
use aikwua_telemetry::batch::{DEMO_PARAMS, MAX_SAMPLES, Sample, batch_energy, batch_high_links, within};
use aikwua_telemetry::pq_meter::{
    MLDSA65_DYNAMIC_PERMS, MLDSA65_STATIC_PERMS, MLDSA65_TOTAL_PERMS, batch_commit, co_committed_attest,
    epoch_nullifier,
};
use aikwua_telemetry::state_chain::{
    MeterState, StateChainError, StateChainPublic, TransitionWitness, build_epoch_witness, epoch_trace,
};
use common::{Rng, TestFacility, compliant};

/// Whether Lean's compiled check of the circuit accepts a trace.
fn accepts(public: &StateChainPublic, trace: &[u64]) -> bool {
    artifacts::state_chain().check_witness(&public.words(), trace).is_ok()
}

/// One epoch's claim, held apart so that a test can bend it before the trace is written.
struct Claim {
    fac: TestFacility,
    samples: Vec<Sample>,
    prev: MeterState,
    next: MeterState,
    public: StateChainPublic,
}

impl Claim {
    fn new(samples: Vec<Sample>) -> Self {
        let mut rng = Rng(5);
        let fac = TestFacility::new(7, 3);
        let mut prev = fac.genesis(&mut rng);
        (prev.epoch, prev.total_energy, prev.total_high_links) = (4, 1_000, 30);
        let next = MeterState {
            epoch: 5,
            total_energy: 1_000 + batch_energy(&samples),
            total_high_links: 30 + batch_high_links(&samples),
            salt: rng.salt(),
            ..prev.clone()
        };
        let host = fac.diode.epoch_nonce_commit(7, 5);
        let public = StateChainPublic {
            meter_id: 7,
            epoch: 5,
            max_total_energy: next.total_energy,
            max_total_high_links: next.total_high_links,
            enrolled_pk_leaf: fac.key.pk_leaf(),
            host_nonce_commit: host,
            prev_state_commit: prev.commit(),
            next_state_commit: next.commit(),
            nullifier: epoch_nullifier(7, 5, fac.key.sk, prev.salt),
            attestation_commit: co_committed_attest(fac.key.sk, host, batch_commit(7, 5, &samples), 5, 7),
        };
        Self { fac, samples, prev, next, public }
    }

    fn accepted(&self) -> bool {
        accepts(&self.public, &epoch_trace(&self.public, &self.samples, &self.prev, &self.next, &self.fac.key))
    }
}

#[test]
fn the_circuit_accepts_exactly_the_batches_within_the_envelope() {
    let hi = Sample { power: 100, link: 65 };
    let lo = Sample { power: 100, link: 64 };
    let ok = |batch: &[Sample]| Claim::new(batch.to_vec()).accepted();
    // Runs of four and five, and power 200 and 201.
    assert!(ok(&[hi, hi, hi, hi, lo, hi, hi, hi, hi]));
    assert!(!ok(&[lo, hi, hi, hi, hi, hi, lo]));
    assert!(ok(&[Sample { power: 200, link: 0 }]));
    assert!(!ok(&[Sample { power: 201, link: 0 }]));
    // The last sample of a full batch, and a run across a word boundary.
    let full = |at: usize, s: Sample| (0..MAX_SAMPLES).map(|i| if i == at { s } else { lo }).collect::<Vec<_>>();
    assert!(!ok(&full(127, Sample { power: 255, link: 0 })));
    for start in [0, 1, 2, 3, 61, 123] {
        let run = |len: usize| (0..MAX_SAMPLES).map(|i| if (start..start + len).contains(&i) { hi } else { lo }).collect::<Vec<_>>();
        assert!(ok(&run(4)), "{start}");
        assert!(!ok(&run(5)), "{start}");
    }

    let mut rng = Rng(0x2026_1202);
    let mut batches = Vec::new();
    for i in 0..2_000usize {
        let n = 1 + rng.below(MAX_SAMPLES as u64) as usize;
        let mut batch = if i % 2 == 0 {
            compliant(&mut rng, n)
        } else {
            let mut near = |lo: u64, n: u64| (lo + rng.below(n)) as u8;
            (0..n.min(12)).map(|_| Sample { power: near(182, 20), link: near(58, 12) }).collect()
        };
        if i % 7 == 0 && batch.len() >= 5 {
            let pos = rng.below((batch.len() - 4) as u64) as usize;
            batch[pos..pos + 5].iter_mut().for_each(|s| s.link = 200);
        }
        batches.push(batch);
    }
    let inside = batches.iter().filter(|b| within(&DEMO_PARAMS, b)).count();
    assert!((200..=1_800).contains(&inside), "{inside}");
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get());
    std::thread::scope(|scope| {
        for part in batches.chunks(batches.len().div_ceil(threads)) {
            scope.spawn(move || part.iter().for_each(|b| assert_eq!(ok(b), within(&DEMO_PARAMS, b), "{b:?}")));
        }
    });
}

#[test]
fn a_bent_claim_is_refused() {
    let claim = || Claim::new(compliant(&mut Rng(77), 128));
    let refused = |bend: &dyn Fn(&mut Claim)| {
        let mut c = claim();
        bend(&mut c);
        !c.accepted()
    };
    assert!(claim().accepted());
    // Budgets are met with equality; one less is refused.
    assert!(refused(&|c| c.public.max_total_energy -= 1));
    assert!(refused(&|c| c.public.max_total_high_links -= 1));
    // A successor that under-reports a total, or moves its epoch.
    for bend in [
        (|c: &mut Claim| c.next.total_energy -= 1) as fn(&mut Claim),
        |c| c.next.total_high_links -= 1,
        |c| c.next.epoch += 1,
        |c| c.next.meter_id += 1,
        |c| c.prev.total_energy += 1,
        |c| c.prev.epoch -= 1,
        |c| c.next.enrolled_pk_leaf[3] ^= 1 << 63,
    ] {
        assert!(refused(&|c| {
            bend(c);
            c.public.next_state_commit = c.next.commit();
            c.public.prev_state_commit = c.prev.commit();
        }));
    }
    // Each public digest, and the key.
    for bend in [
        (|c: &mut Claim| c.public.enrolled_pk_leaf[0] ^= 1) as fn(&mut Claim),
        |c| c.public.host_nonce_commit[1] ^= 1,
        |c| c.public.prev_state_commit[2] ^= 1,
        |c| c.public.next_state_commit[3] ^= 1,
        |c| c.public.nullifier[0] ^= 1,
        |c| c.public.attestation_commit[0] ^= 1,
        |c| c.public.epoch += 1,
        |c| c.public.meter_id += 1,
        |c| c.fac.key.sk[0] ^= 1,
        |c| c.fac.key.tr[0] ^= 1,
        |c| c.fac.key.com_a[1] ^= 1,
        |c| c.fac.key.t1_hash[2] ^= 1,
        |c| c.samples[40].power ^= 1,
    ] {
        assert!(refused(&bend));
    }
    // A total that would pass 2^64.
    assert!(refused(&|c| {
        c.prev.total_energy = u64::MAX;
        c.next.total_energy = u64::MAX.wrapping_add(batch_energy(&c.samples));
        c.public.prev_state_commit = c.prev.commit();
        c.public.next_state_commit = c.next.commit();
        c.public.max_total_energy = u64::MAX;
    }));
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
fn chained_epochs_satisfy_the_circuit_and_forbidden_ones_are_refused_before_proving() {
    let fac = TestFacility::new(7, 3);
    let mut rng = Rng(101);
    let mut state = fac.genesis(&mut rng);
    let transition = |samples, state: &MeterState, epoch, next_salt, max_total_energy| TransitionWitness {
        samples,
        prev_state: state.clone(),
        next_salt,
        meter_key: fac.key.clone(),
        host_nonce_commit: fac.diode.epoch_nonce_commit(7, epoch),
        max_total_energy,
        max_total_high_links: 500,
    };
    let (mut energy, mut high) = (0, 0);
    for epoch in 1..=3u64 {
        let samples = compliant(&mut rng, 128);
        energy += batch_energy(&samples);
        high += batch_high_links(&samples);
        let tw = transition(samples, &state, epoch, rng.salt(), 100_000);
        let (public, next, trace) = build_epoch_witness(&tw).expect("honest epoch");
        assert!(accepts(&public, &trace));
        assert_eq!((public.epoch, next.total_energy, next.total_high_links), (epoch, energy, high));
        assert_eq!((public.prev_state_commit, public.next_state_commit), (state.commit(), next.commit()));
        state = next;
    }

    let refused = |samples: Vec<Sample>, cap| build_epoch_witness(&transition(samples, &state, 4, [0; 4], cap)).unwrap_err();
    let good = compliant(&mut rng, 128);
    assert!(matches!(refused(good.clone(), state.total_energy), StateChainError::BudgetExceeded(_)));
    let mut over_power = good.clone();
    over_power[17] = Sample { power: 201, link: 0 };
    assert!(matches!(refused(over_power, 200_000), StateChainError::InvalidBatch(_)));
    let mut long_run = good;
    long_run[30..35].iter_mut().for_each(|s| s.link = 200);
    assert!(matches!(refused(long_run, 200_000), StateChainError::InvalidBatch(_)));
}
