// SPDX-License-Identifier: AGPL-3.0-or-later
//! A request reaches an anonymous wallet with its guardian proof, in one turn of the poster.
//! Nothing else takes one of the sixteen lanes, and a guardian releases by the wallet it was named.

mod common;

use common::{Authorities, Device, HOUR, TIMELOCK, charter, limits};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Proven};
use wallet_authority::{
    Envelope, Gate, Keys, Refusal, State, Turn,
    anonymous_recovery::{Enrollment, GuardianBook, Pqtr16Proof},
};

#[test]
fn anonymous_recovery_requires_fresh_releases_and_the_full_timelock() {
    let clocks = [1, 2].map(Authorities::clock);
    let witnesses = [50, 51, 52].map(Device::new);
    let mut charter = charter(&witnesses.each_ref(), &clocks.each_ref(), &[]);
    let gate = Gate::threshold(2, 3).unwrap();
    let enrollment = Enrollment::new(&charter, &gate).unwrap();
    let invitation = enrollment.invitation();
    assert!(invitation.schedule() == enrollment.schedule());
    let book = |i: usize| GuardianBook::new(pqtr_sched::Master::from_secret([11 + i as u8; 32].into()), 11 + i as u32);
    let mut guardians: [GuardianBook; 8] = std::array::from_fn(|i| book(i));
    let commitments: [_; 8] = std::array::from_fn(|i| guardians[i].enroll(&invitation).unwrap());
    // Enrolling again is the same commitment; another invitation for this wallet is refused.
    assert_eq!(guardians[0].enroll(&invitation).unwrap(), commitments[0]);
    let mut altered = invitation;
    altered.inner[0] ^= 1;
    assert!(guardians[0].enroll(&altered).is_err());
    assert_eq!(guardians[0].enrolled().collect::<Vec<_>>(), [invitation]);

    let mut another = charter.clone();
    another.name[0] ^= 1;
    let unrelated = Enrollment::new(&another, &gate).unwrap();
    // A guardian with the same master and member number, invited to another wallet with this
    // wallet's inner digest, commits to other events: what it would release there counts nowhere here.
    let elsewhere = wallet_authority::anonymous_recovery::Invitation { inner: invitation.inner, ..unrelated.invitation() };
    assert_ne!(elsewhere.home, invitation.home);
    let mut twin = book(0);
    assert_ne!(twin.enroll(&elsewhere).unwrap(), commitments[0]);
    let stray = twin.release(&elsewhere.home, 0).unwrap();
    assert!(stray.verify(&commitments[0], enrollment.schedule().event(0)).is_err());
    assert!(twin.release(&invitation.home, 0).is_err());
    assert!(guardians[0].release(&invitation.home, 16).is_err());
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
            Turn::Post { .. } | Turn::OpenAnonymous { .. } => vec![(0, poster.sign(&digest))],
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
    let thief = Device::new(32);
    let prove = |to: &Device, request, release| {
        let releases = [0, 2].map(|i| (i, guardians[i as usize].release(&invitation.home, release).unwrap()));
        Pqtr16Proof::prove(&charter, 0, request, &keys(to), &tree, &releases)
    };
    let open = |to: &Device, proof| Turn::OpenAnonymous { seat: 0, keys: keys(to), proof };

    // The poster alone makes no request: sixteen posts leave every lane where it was.
    let genesis = state.clone();
    for _ in 0..16 {
        assert!(matches!(apply(&state, Turn::Post { seat: 0, keys: keys(&thief) }), Err(Refusal::Recovery(_))));
    }
    assert_eq!(state, genesis);
    let first = state.next_lane(0).unwrap();
    let proof = prove(&new, first, first).unwrap();
    let mut other = charter.clone();
    other.name[31] ^= 1;
    assert!(proof.verify(&other, 0, first, &keys(&new)).is_err());
    assert!(proof.verify(&charter, 1, first, &keys(&new)).is_err());
    other = charter.clone();
    other.solana.as_mut().unwrap()[31] ^= 1;
    assert_ne!(charter.digest(), other.digest());
    assert!(proof.verify(&other, 0, first, &keys(&new)).is_err());
    other = charter.clone();
    other.anonymous_guardians.as_mut().unwrap().guardian_policy_root[49] ^= 1;
    assert!(proof.verify(&other, 0, first, &keys(&new)).is_err());
    // The proof is for the new devices it was made with. With the poster's key and this
    // proof in hand, a request for other devices is still refused, and takes no lane.
    assert!(proof.verify(&charter, 0, first, &keys(&thief)).is_err());
    assert!(apply(&state, open(&thief, proof.clone())).is_err());
    let mut bad = proof.clone();
    bad.proof.push(0);
    assert!(state.open_anonymous(&charter, 0, &keys(&new), &bad).is_err());
    bad = proof.clone();
    bad.proof[100] ^= 1;
    assert!(state.open_anonymous(&charter, 0, &keys(&new), &bad).is_err());
    assert_eq!(state, genesis);
    assert!(apply(&state, Turn::Open { seat: 0, releases: vec![] }).is_err());
    // Without the poster's signature the proof opens nothing.
    let unsigned = Envelope { turn: open(&new, proof.clone()), approval: vec![], witnesses: vec![] };
    assert!(state.admit(&charter, &ring, &unsigned).is_err());

    state = apply(&state, open(&new, proof.clone())).unwrap();
    assert_eq!((state.claim(0).unwrap().lane, state.claim(0).unwrap().ready), (first, Some(TIMELOCK)));
    assert!(apply(&state, open(&new, proof.clone())).is_err());
    // An open request stands against the poster: only another accepted proof replaces it.
    let open_state = state.clone();
    assert!(apply(&state, Turn::Post { seat: 0, keys: keys(&thief) }).is_err());
    assert_eq!(state, open_state);
    state = apply(&state, Turn::VetoClaim { seat: 0 }).unwrap();
    let second = state.next_lane(0).unwrap();
    assert_ne!(first, second);
    assert!(matches!(apply(&state, open(&new, proof)), Err(Refusal::Recovery(_))));
    assert!(prove(&new, second, first).is_err());
    state = apply(&state, open(&new, prove(&new, second, second).unwrap())).unwrap();
    assert_eq!(state.claim(0).unwrap().ready, Some(TIMELOCK));
    assert_eq!(state.seats[0].count, 2);

    let tick = |time| Turn::Tick { time, releases: vec![(0, clocks[0].tick(time)), (1, clocks[1].tick(time))] };
    state = apply(&state, tick(TIMELOCK - HOUR)).unwrap();
    assert_eq!(apply(&state, Turn::Finish { seat: 0 }), Err(Refusal::Recovery("its time has not come")));
    state = apply(&state, tick(TIMELOCK)).unwrap();
    state = apply(&state, Turn::Finish { seat: 0 }).unwrap();
    assert_eq!(state.keys, keys(&new));
    assert_eq!(state.key_epoch, 1);
    assert!(state.claim(0).is_err());
}
