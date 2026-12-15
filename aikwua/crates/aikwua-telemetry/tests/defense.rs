//! Standalone verifier controls. The node suite also pairs actual signed
//! StreamReinsPIRe answers with court openings and segment expiry.
mod common;

use aikwua_telemetry::{
    SecurityTier,
    defense::{Archive, Enrollment, Error, Job, Ticket, prepare},
    state_chain::{StateChainError, TransitionWitness, prove_epoch},
};
use common::{Rng, TestFacility, compliant};
use std::{fs, process::Command, time::SystemTime};

#[test]
fn independent_meter_auditor() {
    let facility = TestFacility::new(17, 49);
    let mut rng = Rng(398);
    let genesis = facility.genesis(&mut rng);
    let enrollment = Enrollment {
        meter_id: 17,
        enrolled_pk_leaf: facility.key.pk_leaf(),
        genesis: genesis.commit(),
        tier: SecurityTier::Everyday80,
        max_energy: 80_000,
        max_high_links: 400,
    };
    let path = std::env::temp_dir().join(format!(
        "aikwua-{}-{}",
        std::process::id(),
        SystemTime::now()
            .duration_since(SystemTime::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&path).unwrap();
    let directory = path.join("epochs");
    fs::create_dir(&directory).unwrap();
    let mut archive = Archive::reopen(&directory, enrollment, &[]).unwrap();
    let mut competing = Archive::reopen(&directory, enrollment, &[]).unwrap();
    let job = Job {
        receipt: [5; 32],
        diode: facility.diode.epoch_nonce_commit(17, 1),
    };
    let witness = TransitionWitness {
        samples: compliant(&mut rng, 128),
        prev_state: genesis,
        next_salt: rng.salt(),
        meter_key: facility.key,
        host_nonce_commit: job.challenge(),
        max_total_energy: enrollment.max_energy,
        max_total_high_links: enrollment.max_high_links,
    };
    let (public, next, proof, _) = prove_epoch(&witness, enrollment.tier, [89; 32]).unwrap();
    let mut bad = public.clone();
    bad.max_total_energy += 1;
    assert!(matches!(
        archive.admit(job, &bad, &proof),
        Err(Error::Budget)
    ));
    assert_eq!(archive.head().0, 0);
    let (pin, frame) = prepare(job, &public, &proof).unwrap();
    let mut auditor_input = enrollment.to_bytes().to_vec();
    auditor_input.extend_from_slice(&pin.to_bytes());
    fs::write(path.join("audit.pin"), auditor_input).unwrap();
    let mut malformed = pin.to_bytes();
    malformed[32..40].fill(255);
    assert!(matches!(
        Ticket::from_bytes(&malformed),
        Err(Error::BadEvidence)
    ));
    // A candidate ticket before publication cannot authorize an empty archive.
    assert!(matches!(
        Archive::reopen(&directory, enrollment, &[pin]),
        Err(Error::Io(_))
    ));
    let admitted = archive.admit(job, &public, &proof).unwrap();
    assert_eq!(admitted.ticket, pin);
    assert_eq!(archive.head(), (1, next.commit()));
    assert_eq!(admitted.bytes, 104 + proof.byte_len());
    assert!(
        matches!(competing.admit(job,&public,&proof),Err(Error::Io(ref e)) if e.kind()==std::io::ErrorKind::AlreadyExists)
    );
    assert_eq!(competing.head().0, 0);
    drop(archive);
    // Ignore the admission result. A fresh verifier reconstructs the head from
    // the pending pin after publication even if its acknowledgment was lost.
    let audit = || {
        Command::new(env!("CARGO_BIN_EXE_audit-meter"))
            .arg(&directory)
            .arg(path.join("audit.pin"))
            .output()
            .unwrap()
    };
    let result = audit();
    assert!(result.status.success(), "{:?}", result.stderr);
    assert!(
        String::from_utf8(result.stdout)
            .unwrap()
            .contains("Everyday80 epoch=1")
    );
    let mut recovered = Archive::reopen(&directory, enrollment, &[pin]).unwrap();
    assert_eq!(recovered.head(), (1, next.commit()));
    assert!(matches!(
        recovered.admit(job, &public, &proof),
        Err(Error::DuplicateJob)
    ));
    assert!(matches!(
        Archive::reopen(&directory, enrollment, &[]),
        Err(Error::StaleTickets)
    ));
    let stronger = Enrollment {
        tier: SecurityTier::Standard128,
        ..enrollment
    };
    assert!(matches!(
        Archive::reopen(&directory, stronger, &[pin]),
        Err(Error::Chain(_))
    ));
    // Even a fresh digest for these same bytes cannot substitute another job.
    let (changed, _) = prepare(
        Job {
            receipt: [6; 32],
            ..job
        },
        &public,
        &proof,
    )
    .unwrap();
    assert!(matches!(
        Archive::reopen(&directory, enrollment, &[changed]),
        Err(Error::Chain(_))
    ));
    let job2 = Job {
        receipt: [7; 32],
        diode: facility.diode.epoch_nonce_commit(17, 2),
    };
    let witness2 = TransitionWitness {
        prev_state: next.clone(),
        next_salt: rng.salt(),
        host_nonce_commit: job2.challenge(),
        ..witness.clone()
    };
    let (second, next2, proof2, _) = prove_epoch(&witness2, enrollment.tier, [90; 32]).unwrap();
    // A different epoch and a matching predecessor still need a fresh nullifier.
    let mut repeated = second.clone();
    repeated.nullifier = public.nullifier;
    assert!(matches!(
        recovered.admit(job2, &repeated, &proof2),
        Err(Error::Chain(StateChainError::ReplayedNullifier))
    ));
    assert_eq!(recovered.head(), (1, next.commit()));
    let pin2 = recovered.admit(job2, &second, &proof2).unwrap().ticket;
    let both = Archive::reopen(&directory, enrollment, &[pin, pin2]).unwrap();
    assert_eq!(both.head(), (2, next2.commit()));

    let file = directory.join("1.epoch");
    let paused = directory.join("1.pending-test");
    fs::rename(&file, &paused).unwrap();
    assert!(matches!(
        Archive::reopen(&directory, enrollment, &[]),
        Err(Error::StaleTickets)
    ));
    fs::rename(&paused, &file).unwrap();
    fs::rename(directory.join("2.epoch"), directory.join("02.epoch")).unwrap();
    assert!(Archive::reopen(&directory, enrollment, &[pin]).is_ok());
    assert_eq!(fs::read(&file).unwrap(), frame);
    fs::write(&file, &frame[..frame.len() - 1]).unwrap();
    assert!(matches!(
        Archive::reopen(&directory, enrollment, &[pin]),
        Err(Error::BadEvidence)
    ));
    assert_eq!(fs::metadata(&file).unwrap().len(), frame.len() as u64 - 1);
    assert!(!audit().status.success());
    fs::remove_dir_all(path).unwrap();
}
