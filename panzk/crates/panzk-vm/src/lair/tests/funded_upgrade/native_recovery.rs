//! Reuse the Lair's own publication and cold archive path for the funded
//! upgrade. The launcher supplies no stage, checkpoint bytes or winner pin.
//! As in continuation::archive, one intact trusted directory orders writes.
use super::*;
use crate::anchor_powercall::{AnchorPortalHost, Publication, PublicationError};
use crate::lair::continuation::archive;
use std::{path::Path, process::Command};

const ROOT: &str = "DWW_NATIVE_UPGRADE_CHILD";
const CASE: &str = "lair::tests::funded_upgrade::restart::native_recovery::paid_restart";
const AFTER_PUBLICATION: i32 = 72;
const BODY_UNAVAILABLE: i32 = 73;

fn portal() -> AnchorPortalHost {
    AnchorPortalHost::new(sha256(b"test/lair/paid-upgrade/v1"), 1, 6, false).unwrap()
}

// The initial slot names the receiver's terms, never a candidate.
fn genesis_slot() -> [u8; 32] {
    let (home, _, signer) = bare(HOST, Requirement::Lean);
    let (_, bounty) = funded(&signer);
    sha256(&binding(&home, &bounty))
}

// The optional Powercall replay gets the three committed host images
// after a successful audit. Only the portal selects their order. The
// example independently opens each image under its SHA-256 pin.
fn replay_powercall(root: &Path, p: &AnchorPortalHost, mut slot: [u8; 32]) {
    let Some(binary) = std::env::var_os("DWW_POWERCALL_EVIDENCE") else {
        return;
    };
    let store = root.join("store");
    let evidence = root.join("evidence");
    fs::create_dir(&evidence).unwrap();
    let mut replay = Command::new(binary);
    replay.arg(&evidence).env_remove("DWW_FUNDED_UPGRADE");
    for _ in 0..3 {
        slot = archive::head(p, &store, slot).unwrap().unwrap();
        let body = archive::read(&store, slot).unwrap();
        let pin: String = sha256(&body).iter().map(|b| format!("{b:02x}")).collect();
        fs::write(evidence.join(&pin), body).unwrap();
        replay.arg(pin);
    }
    assert!(replay.status().unwrap().success());
    eprintln!("Replayed three portal-selected images through Powercall");
}

fn step(root: &Path) {
    let store = root.join("store");
    let p = portal();
    let mut slot = genesis_slot();
    let mut stage = 1u8;
    while let Some(next) = archive::head(&p, &store, slot).unwrap() {
        assert!(stage < 5, "unexpected decision after spend");
        slot = next;
        stage += 1;
    }
    let work = root.join(format!("worker-{stage}"));
    if stage > 1 {
        // read() authenticates the body at the selected address. Missing
        // bytes must stop recovery, never select an older authorisation.
        let body = archive::read(&store, slot).unwrap_or_else(|_| {
            std::process::exit(BODY_UNAVAILABLE);
        });
        fs::create_dir(&work).unwrap();
        fs::write(work.join("pin"), sha256(&body)).unwrap();
        fs::write(work.join("input"), body).unwrap();
    } else {
        fs::create_dir(&work).unwrap();
    }
    if stage <= 2 {
        let certs = PathBuf::from(std::env::var_os("DWW_FUNDED_UPGRADE").unwrap());
        if stage == 1 {
            fs::copy(certs.join("genesis.cert"), work.join("genesis.cert")).unwrap();
        }
        fs::copy(certs.join("upgrade.cert"), work.join("upgrade.cert")).unwrap();
    }
    run_phase(work.clone(), stage);
    if stage != 5 {
        let image = fs::read(work.join("output")).unwrap();
        archive::commit(&p, &store, slot, &image).unwrap();
        // The parent receives no digest or ACK from the publishing worker.
        if stage == 2 {
            std::process::exit(AFTER_PUBLICATION);
        }
    }
    fs::write(root.join(format!("ack-{stage}")), [stage]).unwrap();
}

#[test]
#[ignore = "requires genesis.cert and upgrade.cert under DWW_FUNDED_UPGRADE"]
fn paid_restart() {
    if let Some(root) = std::env::var_os(ROOT) {
        return step(Path::new(&root));
    }
    let root = std::env::temp_dir().join(format!(
        "paid-lair-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    fs::create_dir(&root).unwrap();
    let store = root.join("store");
    fs::create_dir(&store).unwrap();
    let p = portal();
    let first = genesis_slot();
    for stage in 1u8..=5 {
        let mut child = Command::new(std::env::current_exe().unwrap());
        child
            .args([
                "--ignored",
                "--exact",
                CASE,
                "--nocapture",
                "--test-threads=1",
            ])
            .env(ROOT, &root);
        if stage >= 3 {
            child.env_remove("DWW_FUNDED_UPGRADE");
        }
        let exit = child.status().unwrap();
        let ack = root.join(format!("ack-{stage}"));
        if stage == 2 {
            assert_eq!(exit.code(), Some(AFTER_PUBLICATION));
            assert!(!ack.exists());
            let parked = archive::head(&p, &store, first).unwrap().unwrap();
            let paid = archive::head(&p, &store, parked).unwrap().unwrap();
            assert_ne!(parked, paid);
            assert_eq!(
                p.publish_successor(&store, parked, paid).unwrap(),
                Publication::Replay
            );
            assert!(matches!(p.publish_successor(&store, parked, first),
                Err(PublicationError::Conflict { winner }) if winner == paid));
            fs::remove_dir_all(root.join("worker-2")).unwrap();
            // Withhold only the selected body. Keep both decisions and the
            // fully valid pre-payment image. A fresh reader has no certs.
            let body = archive::read(&store, paid).unwrap();
            let file: String = paid.iter().map(|b| format!("{b:02x}")).collect();
            fs::rename(store.join(file), root.join("withheld")).unwrap();
            let stale = archive::read(&store, parked).unwrap();
            assert!(archive::commit(&p, &store, parked, &stale).is_err());
            let blocked = child.env_remove("DWW_FUNDED_UPGRADE").status().unwrap();
            assert_eq!(blocked.code(), Some(BODY_UNAVAILABLE));
            assert!(!root.join("worker-3").exists() && !root.join("ack-3").exists());
            assert_eq!(archive::head(&p, &store, parked).unwrap(), Some(paid));
            assert_eq!(archive::head(&p, &store, paid).unwrap(), None);
            assert_eq!(archive::commit(&p, &store, parked, &body).unwrap(), paid);
            eprintln!(
                "lost award ACK: exact replay, conflicting successor refused, missing body blocked"
            );
            continue;
        } else {
            assert!(exit.success(), "worker {stage} failed");
            assert_eq!(fs::read(ack).unwrap(), [stage]);
        }
        // Retire only this test's staging directory before the next process.
        fs::remove_dir_all(root.join(format!("worker-{stage}"))).unwrap();
    }
    replay_powercall(&root, &p, first);
    fs::remove_dir_all(&root).unwrap();
}
