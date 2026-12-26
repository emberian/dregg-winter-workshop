// SPDX-License-Identifier: AGPL-3.0-or-later
//! A second signed request needs its own guardian releases, even for the same replacement keys.

mod common;

use common::{Authorities, Device, HOUR, TIMELOCK, charter, limits};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Proven};
use wallet_authority::{
    Envelope, Gate, Keys, Refusal, State, Turn,
    anonymous_recovery::{Enrollment, Pqtr16Proof},
};

#[test]
fn anonymous_recovery_requires_fresh_releases_and_the_full_timelock() {
    let clocks = [1, 2].map(Authorities::clock);
    let witnesses = [50, 51, 52].map(Device::new);
    let mut charter = charter(&witnesses.each_ref(), &clocks.each_ref(), &[]);
    let gate = Gate::threshold(2, 3).unwrap();
    let enrollment = Enrollment::new(&charter, &gate).unwrap();
    let schedule = enrollment.schedule();
    let guardians: [Authorities; 8] = std::array::from_fn(|i| {
        let master = pqtr_sched::Master::from_secret([11 + i as u8; 32].into());
        let epoch = master.commit(11 + i as u32, &schedule.tags()).unwrap();
        Authorities(master, epoch)
    });
    let commitments = guardians.each_ref().map(|g| g.1.commitment());
    let mut another = charter.clone();
    another.name[0] ^= 1;
    let unrelated = Enrollment::new(&another, &gate).unwrap();
    assert!(unrelated.finish(&mut another, commitments).is_err());
    assert!(another.anonymous_guardians.is_none());
    let tree = enrollment.finish(&mut charter, commitments).unwrap();
    let poster = Device::new(0x70);
    let old = Device::new(30);
    let new = Device::new(31);
    let mut ring = DeviceKeys::default();
    for device in [&old, &new, &poster].into_iter().chain(&witnesses) {
        ring.add(&device.pk).unwrap();
    }
    let keys = |d: &Device| Keys::thresholds(vec![d.authority()], [1; 3]).unwrap();
    let (charter, mut state) = wallet_authority::settle::on_ledger(charter, keys(&old), limits(), 0, 1).unwrap();

    let apply = |state: &State, turn: Turn| -> Result<State, Refusal> {
        let digest = state.signing_digest(&charter, &turn)?;
        let approval = match &turn {
            Turn::Post { .. } => vec![(0, poster.sign(&digest))],
            Turn::VetoClaim { .. } => vec![(0, old.sign(&digest))],
            _ => vec![],
        };
        let witnesses = if matches!(turn, Turn::Finish { .. }) {
            witnesses.iter().enumerate().map(|(i, w)| (i as u8, w.sign(&digest))).collect()
        } else {
            vec![]
        };
        state.admit(&charter, &ring, &Envelope { turn, approval, witnesses })?.settle(&Proven::default())
    };
    let post = || Turn::Post { seat: 0, keys: keys(&new) };
    let prove = |request, release| {
        let releases = [0, 2].map(|i| {
            let g = &guardians[i as usize];
            (i, g.0.release(&g.1, schedule.event(release)).unwrap())
        });
        Pqtr16Proof::prove(&charter, 0, request, &tree, &releases)
    };
    let open = |proof| Turn::OpenAnonymous { seat: 0, proof };

    state = apply(&state, post()).unwrap();
    let first = state.claim(0).unwrap().lane;
    let proof = prove(first, first).unwrap();
    let mut other = charter.clone();
    other.name[31] ^= 1;
    assert!(proof.verify(&other, 0, first).is_err());
    assert!(proof.verify(&charter, 1, first).is_err());
    other = charter.clone();
    other.solana.as_mut().unwrap()[31] ^= 1;
    assert_ne!(charter.digest(), other.digest());
    assert!(proof.verify(&other, 0, first).is_err());
    other = charter.clone();
    other.anonymous_guardians.as_mut().unwrap().guardian_policy_root[49] ^= 1;
    assert!(proof.verify(&other, 0, first).is_err());
    let before = state.clone();
    let mut bad = proof.clone();
    bad.proof.push(0);
    assert!(state.open_anonymous(&charter, 0, &bad).is_err());
    bad = proof.clone();
    bad.proof[100] ^= 1;
    assert!(state.open_anonymous(&charter, 0, &bad).is_err());
    assert_eq!(state, before);
    assert!(apply(&state, Turn::Open { seat: 0, releases: vec![] }).is_err());
    state = apply(&state, open(proof.clone())).unwrap();
    assert!(apply(&state, open(proof.clone())).is_err());
    state = apply(&state, Turn::VetoClaim { seat: 0 }).unwrap();
    state = apply(&state, post()).unwrap();
    let second = state.claim(0).unwrap().lane;
    assert_ne!(first, second);
    assert!(matches!(apply(&state, open(proof)), Err(Refusal::Recovery(_))));
    assert!(prove(second, first).is_err());
    state = apply(&state, open(prove(second, second).unwrap())).unwrap();
    assert_eq!(state.claim(0).unwrap().ready, Some(TIMELOCK));

    let tick = |time| Turn::Tick { time, releases: vec![(0, clocks[0].tick(time)), (1, clocks[1].tick(time))] };
    state = apply(&state, tick(TIMELOCK - HOUR)).unwrap();
    assert_eq!(apply(&state, Turn::Finish { seat: 0 }), Err(Refusal::Recovery("its time has not come")));
    state = apply(&state, tick(TIMELOCK)).unwrap();
    state = apply(&state, Turn::Finish { seat: 0 }).unwrap();
    assert_eq!(state.keys, keys(&new));
    assert_eq!(state.key_epoch, 1);
    assert!(state.claim(0).is_err());
}
