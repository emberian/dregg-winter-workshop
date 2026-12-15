//! Use independent portal instances and the real shared-directory publication
//! backend. The meter tests supply the replay and delegated-authority checks.
use super::super::{handoff_predecessor, GenerationHandoff};
use super::{AnchorPortalHost, HandoffWinner, PortalHandoff};
use crate::bonsai_engine::StapledStepChain;
use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms as Terms;
use std::{fs, path::Path, sync::Barrier};

const SCOPE: [u8; 32] = [11; 32];
const FIRST: [u8; 32] = [21; 32];
const SECOND: [u8; 32] = [22; 32];

fn host(kernel: u8) -> AnchorPortalHost {
    AnchorPortalHost::new([kernel; 32], 400, 6, false).unwrap()
}

fn lease(owner: u8) -> Terms {
    Terms::open_from_seed(&[owner; 32], 4, 2, 500, [owner; 32], [42; 32]).unwrap()
}

// Generate the same candidate a paid prefix would transfer. The synthetic
// commitments here isolate the ordering decision from model execution.
fn grant(donor: &Terms, recipient: u8, tick: u32) -> [u8; 32] {
    let prompt = [33; 32];
    let tokens = vec![19; tick as usize];
    let mut chain = StapledStepChain::new(prompt);
    for (i, token) in tokens.iter().enumerate() {
        chain.advance(i as u64, *token);
    }
    GenerationHandoff::from_verified_prefix(
        SCOPE,
        donor,
        tick,
        if tick == 1 { FIRST } else { SECOND },
        &[41; 48],
        None,
        &lease(recipient),
        [30; 32],
        prompt,
        chain.digest(),
        65536,
        tokens,
    )
    .unwrap()
    .digest()
}

fn start(dir: &Path, donor: &Terms) {
    PortalHandoff::new(&host(7), dir)
        .continue_step(SCOPE, donor, 0, [0; 32], FIRST)
        .unwrap();
}

#[test]
fn same_kernel_recovers_one_winner_after_restart() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let donor = lease(43);
    let key = handoff_predecessor(SCOPE, &donor);
    let chosen = grant(&donor, 44, 1);
    start(dir, &donor);
    {
        let controller = host(7);
        let mut publisher =
            PortalHandoff::at_boundary(&controller, dir, SCOPE, &donor, 1, FIRST).unwrap();
        assert_eq!(publisher.lookup(key).unwrap(), None);
        assert_eq!(publisher.choose(key, chosen).unwrap(), chosen);
    }
    let fresh = host(7);
    let mut retry = PortalHandoff::at_boundary(&fresh, dir, SCOPE, &donor, 1, FIRST).unwrap();
    assert_eq!(retry.lookup(key).unwrap(), Some(chosen));
    assert_eq!(
        PortalHandoff::new(&fresh, dir).lookup(key).unwrap(),
        Some(chosen)
    );
    assert!(retry.choose(key, grant(&donor, 45, 1)).is_err());
    assert_eq!(retry.choose(key, chosen).unwrap(), chosen);
    assert_eq!(PortalHandoff::new(&host(8), dir).lookup(key).unwrap(), None);
    assert!(PortalHandoff::new(&fresh, dir)
        .continue_step(SCOPE, &donor, 1, FIRST, SECOND)
        .is_err());
}

#[test]
fn concurrent_continuation_and_transfer_share_one_paid_boundary() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let donor = lease(43);
    let key = handoff_predecessor(SCOPE, &donor);
    let candidate = grant(&donor, 44, 1);
    start(dir, &donor);

    // Neither controller has seen its competitor's operation. The barrier
    // pairs two real attempts without relying on sleeps or a scheduling order.
    let gate = Barrier::new(2);
    let (continued, transferred) = std::thread::scope(|scope| {
        let a = scope.spawn(|| {
            let controller = host(7);
            let side = PortalHandoff::new(&controller, dir);
            let observed = side.lookup(key);
            gate.wait();
            assert_eq!(observed.unwrap(), None);
            side.continue_step(SCOPE, &donor, 1, FIRST, SECOND).is_ok()
        });
        let b = scope.spawn(|| {
            let controller = host(7);
            let side = PortalHandoff::at_boundary(&controller, dir, SCOPE, &donor, 1, FIRST);
            gate.wait();
            side.unwrap().choose(key, candidate).is_ok()
        });
        (a.join().unwrap(), b.join().unwrap())
    });
    assert_ne!(continued, transferred);

    // Reopen with neither original host. The same operation must succeed
    // again and its competitor must lose, whichever thread won the race.
    let fresh = host(7);
    let mut boundary = PortalHandoff::at_boundary(&fresh, dir, SCOPE, &donor, 1, FIRST).unwrap();
    let global = PortalHandoff::new(&fresh, dir);
    // Check the receipt before any retry could repair the filesystem.
    assert_eq!(
        global.confirm_step(key, 1, FIRST, SECOND).is_ok(),
        continued
    );
    assert!(global.confirm_step(key, 1, FIRST, [99; 32]).is_err());
    assert!(global.confirm_tip(key, 1).is_err());
    assert_eq!(global.confirm_tip(key, 2).is_ok(), continued);
    assert_eq!(
        global.lookup(key).unwrap(),
        transferred.then_some(candidate)
    );
    assert_eq!(
        global
            .continue_step(SCOPE, &donor, 1, FIRST, SECOND)
            .is_ok(),
        continued
    );
    assert_eq!(boundary.choose(key, candidate).is_ok(), transferred);
    assert!(global
        .continue_step(SCOPE, &donor, 1, FIRST, [99; 32])
        .is_err());
    if continued {
        assert!(boundary.lookup(key).is_err());
    } else {
        assert_eq!(boundary.lookup(key).unwrap(), Some(candidate));
    }
}

#[test]
fn previous_continuation_does_not_block_the_next_handoff() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let donor = lease(43);
    let key = handoff_predecessor(SCOPE, &donor);
    start(dir, &donor);
    let first = host(7);
    let mut stale = PortalHandoff::at_boundary(&first, dir, SCOPE, &donor, 1, FIRST).unwrap();
    PortalHandoff::new(&host(7), dir)
        .continue_step(SCOPE, &donor, 1, FIRST, SECOND)
        .unwrap();
    assert!(stale.choose(key, grant(&donor, 44, 1)).is_err());
    let fresh = host(7);
    let candidate = grant(&donor, 45, 2);
    let mut next = PortalHandoff::at_boundary(&fresh, dir, SCOPE, &donor, 2, SECOND).unwrap();
    assert_eq!(next.choose(key, candidate).unwrap(), candidate);
    assert!(stale.choose(key, grant(&donor, 44, 1)).is_err());
    assert_eq!(
        PortalHandoff::new(&host(7), dir).lookup(key).unwrap(),
        Some(candidate)
    );
}

#[test]
fn torn_prior_decision_cannot_be_replaced_or_extended() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let donor = lease(43);
    start(dir, &donor);
    let files: Vec<_> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    assert_eq!(files.len(), 1);
    let original = fs::read(&files[0]).unwrap();
    let truncated = &original[..original.len() - 1];
    fs::write(&files[0], truncated).unwrap();
    let fresh = host(7);
    assert!(PortalHandoff::at_boundary(&fresh, dir, SCOPE, &donor, 1, FIRST).is_err());
    let side = PortalHandoff::new(&fresh, dir);
    assert!(side
        .continue_step(SCOPE, &donor, 0, [0; 32], FIRST)
        .is_err());
    assert!(side.continue_step(SCOPE, &donor, 1, FIRST, SECOND).is_err());
    assert_eq!(fs::read(&files[0]).unwrap(), truncated);
    assert_eq!(fs::read_dir(dir).unwrap().count(), 1);
}

#[test]
fn rejected_attempts_leave_the_paid_prefix_available() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let donor = lease(43);
    let key = handoff_predecessor(SCOPE, &donor);
    let candidate = grant(&donor, 44, 1);
    let controller = host(7);
    let mut unbound = PortalHandoff::new(&controller, dir);
    assert!(unbound.confirm_tip(key, 0).is_ok());
    assert!(unbound.choose(key, candidate).is_err());
    assert!(unbound.confirm_step(key, 0, [0; 32], FIRST).is_err());
    assert!(unbound
        .continue_step(SCOPE, &donor, 0, FIRST, SECOND)
        .is_err());
    assert!(PortalHandoff::at_boundary(&controller, dir, SCOPE, &donor, 0, [0; 32]).is_err());
    assert!(PortalHandoff::at_boundary(&controller, dir, SCOPE, &donor, 1, FIRST).is_err());
    assert!(unbound
        .continue_step(SCOPE, &donor, 1, FIRST, SECOND)
        .is_err());
    assert_eq!(fs::read_dir(dir).unwrap().count(), 0);

    start(dir, &donor);
    assert!(unbound
        .continue_step(SCOPE, &donor, 0, [0; 32], SECOND)
        .is_err());
    assert!(unbound
        .continue_step(SCOPE, &donor, 1, SECOND, FIRST)
        .is_err());
    assert!(PortalHandoff::at_boundary(&controller, dir, SCOPE, &donor, 1, SECOND).is_err());
    let mut current =
        PortalHandoff::at_boundary(&controller, dir, SCOPE, &donor, 1, FIRST).unwrap();
    assert!(current.confirm_tip(key, 0).is_err());
    assert!(current.confirm_tip(key, 1).is_ok());
    let foreign = handoff_predecessor(SCOPE, &lease(46));
    let other = tempfile::tempdir().unwrap();
    assert!(current.validate_publication(Some(dir)).is_ok());
    assert!(current.validate_publication(None).is_err());
    assert!(current.validate_publication(Some(other.path())).is_err());
    assert!(current.validate_kernel([7; 32]).is_ok());
    assert!(current.validate_kernel([8; 32]).is_err());
    assert!(current.validate_boundary(key, 1, FIRST).is_ok());
    assert!(current.validate_boundary(key, 2, FIRST).is_err());
    assert!(current.validate_boundary(key, 1, SECOND).is_err());
    assert!(current.validate_boundary(foreign, 1, FIRST).is_err());
    assert!(current.choose(foreign, candidate).is_err());
    assert_eq!(unbound.lookup(foreign).unwrap(), None);
    assert_eq!(current.lookup(key).unwrap(), None);
    assert_eq!(current.choose(key, candidate).unwrap(), candidate);
}

#[test]
fn interrupted_transfer_can_only_republish_its_original_index() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let donor = lease(43);
    let key = handoff_predecessor(SCOPE, &donor);
    let candidate = grant(&donor, 44, 1);
    start(dir, &donor);
    let prior = fs::read_dir(dir).unwrap().next().unwrap().unwrap().path();
    {
        let controller = host(7);
        let mut boundary =
            PortalHandoff::at_boundary(&controller, dir, SCOPE, &donor, 1, FIRST).unwrap();
        assert_eq!(boundary.choose(key, candidate).unwrap(), candidate);
    }

    // Reproduce the interval after the boundary choice and before its
    // lease-wide index. Derive the filename via the public portal API,
    // without coupling this test to its filename hash or record encoding.
    let probe = tempfile::tempdir().unwrap();
    host(7)
        .publish_successor(probe.path(), key, candidate)
        .unwrap();
    let name = fs::read_dir(probe.path())
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .file_name();
    let index = dir.join(name);
    let record = fs::read(&index).unwrap();
    fs::remove_file(&index).unwrap();

    let fresh = host(7);
    let mut retry = PortalHandoff::at_boundary(&fresh, dir, SCOPE, &donor, 1, FIRST).unwrap();
    assert_eq!(retry.lookup(key).unwrap(), None);
    // The missing index cannot make a transfer look like an idle lease.
    assert!(retry.confirm_tip(key, 1).is_err());
    assert!(retry.choose(key, grant(&donor, 45, 1)).is_err());
    assert!(PortalHandoff::new(&fresh, dir)
        .continue_step(SCOPE, &donor, 1, FIRST, SECOND)
        .is_err());
    assert!(!index.exists());
    assert_eq!(retry.choose(key, candidate).unwrap(), candidate);
    assert_eq!(fs::read(&index).unwrap(), record);
    assert_eq!(retry.lookup(key).unwrap(), Some(candidate));

    // A handle opened while the paid prefix was present must still
    // recheck it after a storage loss, even for a matching transfer.
    fs::remove_file(prior).unwrap();
    assert!(retry.lookup(key).is_err());
    assert!(retry.choose(key, candidate).is_err());
    assert_eq!(fs::read(&index).unwrap(), record);
}
