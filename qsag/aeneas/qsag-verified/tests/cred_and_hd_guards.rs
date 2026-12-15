//! Exercise the public, in-place release API and the standalone HD reference machine.
use qsag_verified::cred_and_hd_guards::{
    CredHdGuardError, HdCommittedZeroTest, HdZeroTestPhase, MlDsaBarrierChecks, MlDsaReleaseGate,
};

const SESSION: [u8; 32] = [42; 32];
const OK: MlDsaBarrierChecks = MlDsaBarrierChecks {
    req_session_id: SESSION,
    req_attempt: 7,
    z_norm_ok: true,
    r0_norm_ok: true,
    w1_match: true,
    u_com_bound: true,
};

#[test]
fn release_transfers_once_and_clears_the_callers_buffer_on_retry() {
    let mut gate = MlDsaReleaseGate::new_sealed(SESSION, 7, [17; 32]);
    assert_eq!((gate.session_id(), gate.attempt()), (SESSION, 7));
    let mut out = [255; 32];
    assert_eq!(gate.try_release_z_share_into(OK, &mut out), Ok(()));
    assert_eq!(out, [17; 32]);
    assert!(gate.released() && !gate.aborted());
    assert_eq!(
        gate.try_release_z_share_into(OK, &mut out),
        Err(CredHdGuardError::GateAbortedOrReleased)
    );
    assert_eq!(out, [0; 32]);
    assert!(gate.aborted() && !gate.released());
}

#[test]
fn every_failed_barrier_and_explicit_abort_are_terminal() {
    for checks in [
        Some(MlDsaBarrierChecks {
            req_session_id: [43; 32],
            ..OK
        }),
        Some(MlDsaBarrierChecks {
            req_attempt: 6,
            ..OK
        }),
        Some(MlDsaBarrierChecks {
            z_norm_ok: false,
            ..OK
        }),
        Some(MlDsaBarrierChecks {
            r0_norm_ok: false,
            ..OK
        }),
        Some(MlDsaBarrierChecks {
            w1_match: false,
            ..OK
        }),
        Some(MlDsaBarrierChecks {
            u_com_bound: false,
            ..OK
        }),
        None,
    ] {
        let mut gate = MlDsaReleaseGate::new_sealed(SESSION, 7, [17; 32]);
        if let Some(bad) = checks {
            let mut out = [255; 32];
            assert!(gate.try_release_z_share_into(bad, &mut out).is_err());
            assert_eq!(out, [0; 32]);
        } else {
            gate.abort_in_place();
        }
        assert!(gate.aborted() && !gate.released());
        let mut out = [255; 32];
        assert_eq!(
            gate.try_release_z_share_into(OK, &mut out),
            Err(CredHdGuardError::GateAbortedOrReleased)
        );
        assert_eq!(out, [0; 32]);
    }
}

#[test]
fn hd_reference_commits_before_opening_and_quarantines_failed_sessions() {
    let fresh = || HdCommittedZeroTest::new_awaiting_peer_commit(SESSION, 3, 11);
    let (early, err) = fresh().open_local_residual(SESSION);
    assert!(err.is_err());
    let opened = || {
        let gate = fresh();
        assert_eq!((gate.session_id(), gate.modulus_q()), (SESSION, 11));
        let (gate, result) = gate.freeze_peer_commitment(SESSION, [9; 32]);
        result.unwrap();
        let (gate, local) = gate.open_local_residual(SESSION);
        assert_eq!(local, Ok(3));
        gate
    };
    let (verified, result) = opened().verify_peer_opening(SESSION, [9; 32], 8);
    result.unwrap();
    assert_eq!(verified.phase(), HdZeroTestPhase::VerifiedZero);
    let (bad, result) = opened().verify_peer_opening(SESSION, [8; 32], 8);
    assert_eq!(
        result,
        Err(CredHdGuardError::PeerCommitmentMismatchQuarantined)
    );
    for rejected in [early, bad, fresh().quarantine()] {
        assert!(rejected.family_quarantined());
        let (next, result) = rejected.freeze_peer_commitment(SESSION, [9; 32]);
        assert_eq!(result, Err(CredHdGuardError::FamilyQuarantined));
        assert_eq!(next.phase(), HdZeroTestPhase::FamilyQuarantined);
    }
}
