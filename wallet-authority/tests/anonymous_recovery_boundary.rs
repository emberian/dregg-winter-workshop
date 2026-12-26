// SPDX-License-Identifier: AGPL-3.0-or-later
//! A second signed request needs its own guardian releases, even for the same replacement keys.

mod common;

use common::{Authorities, Device, HOUR, TIMELOCK, charter, limits};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, Proven};
use wallet_authority::{
    Envelope, Gate, Keys, Refusal, State, Turn,
    anonymous_recovery::{AnonymousGuardianCharter, AnonymousRecoveryOpening, encode_guardian_commitment},
};

#[test]
fn anonymous_recovery_requires_fresh_releases_and_the_full_timelock() {
    let guardians = [11, 12, 13].map(Authorities::guardian);
    let commitments = guardians.each_ref().map(|g| encode_guardian_commitment(&g.1.commitment()));
    let salt = [42; 32];
    let (policy, tree) =
        AnonymousGuardianCharter::new_with_salt(salt, Gate::threshold(2, 3).unwrap(), &commitments).unwrap();
    let clocks = [1, 2].map(Authorities::clock);
    let witnesses = [50, 51, 52].map(Device::new);
    let mut charter = charter(&witnesses.each_ref(), &clocks.each_ref(), &[]);
    charter.anonymous_guardians = Some(policy);
    let poster = Device::new(0x70);
    let old = Device::new(30);
    let new = Device::new(31);
    let mut ring = DeviceKeys::default();
    for device in [&old, &new, &poster].into_iter().chain(&witnesses) {
        ring.add(&device.pk).unwrap();
    }
    let keys = |d: &Device| Keys::thresholds(vec![d.authority()], [1; 3]).unwrap();
    let mut state = State::genesis(&charter, keys(&old), limits(), 0).unwrap();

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
    let open = |request, release| {
        let proofs = [0, 2].map(|i| tree.opening_witness(i, guardians[i as usize].release(release)).unwrap());
        let opening = AnonymousRecoveryOpening::build(&charter, salt, &tree, request, proofs.into()).unwrap();
        Turn::OpenAnonymous { seat: 0, opening: Box::new(opening) }
    };

    state = apply(&state, post()).unwrap();
    let first = state.claim(0).unwrap().lane;
    state = apply(&state, open(first, first)).unwrap();
    assert_eq!(state.spent_recovery_nullifiers.len(), 2);
    state = apply(&state, Turn::VetoClaim { seat: 0 }).unwrap();
    state = apply(&state, post()).unwrap();
    let second = state.claim(0).unwrap().lane;
    assert_ne!(first, second);
    assert!(matches!(apply(&state, open(first, first)), Err(Refusal::Recovery(_))));
    // Rebuild the statement and nullifiers for the current request but supply old releases.
    assert!(matches!(apply(&state, open(second, first)), Err(Refusal::Recovery(_))));
    state = apply(&state, open(second, second)).unwrap();
    assert_eq!(state.spent_recovery_nullifiers.len(), 4);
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
