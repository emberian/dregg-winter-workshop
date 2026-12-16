//! Independent operator authority. Keep this file in the private service
//! directory under its exclusive process lock, separately from replaceable
//! worker snapshots. Never reconstruct it from a journal or remote claims.
use crate::{
    bonsai_engine::meter::{WorkerJournal, WorkerMeter},
    paid_service::{LiveLease, PaidWorker},
};
use dreggference_wire::tab_voucher::TabTickFrame;
use serde::{Deserialize, Serialize};
use std::os::unix::fs::OpenOptionsExt;
use std::{
    fs::{self, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
};

#[derive(Clone, Serialize, Deserialize, PartialEq, Eq)]
#[serde(deny_unknown_fields)]
struct Intent {
    frame: Vec<u8>,
    tick: u32,
    digest: [u8; 32],
}
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Frontier {
    version: u32,
    job: [u8; 32],
    worker: [u8; 32],
    rate: u64,
    confirmed: u32,
    intent: Option<Intent>,
}
fn path(file: &Path) -> PathBuf {
    file.with_extension("frontier")
}
fn read(file: &Path) -> Result<Frontier, String> {
    let p = path(file);
    let meta = fs::symlink_metadata(&p).map_err(|e| e.to_string())?;
    if !meta.is_file() || meta.len() > 4096 {
        return Err("invalid operator frontier file".into());
    }
    let state: Frontier = serde_json::from_slice(&fs::read(p).map_err(|e| e.to_string())?)
        .map_err(|e| e.to_string())?;
    if state.version != 1 || state.job == [0; 32] || state.worker == [0; 32] || state.rate == 0 {
        return Err("invalid operator frontier binding".into());
    }
    match &state.intent {
        None if state.confirmed != 0 => {
            return Err("confirmed frontier lacks payment authorization".into())
        }
        Some(i) => {
            let frame = TabTickFrame::from_wire_bytes(&i.frame)
                .map_err(|_| "invalid retained payment frame")?;
            if i.tick == 0
                || frame.tick != i.tick
                || !(i.tick == state.confirmed || state.confirmed.checked_add(1) == Some(i.tick))
            {
                return Err("invalid retained payment frontier".into());
            }
        }
        _ => {}
    }
    Ok(state)
}
fn save(file: &Path, state: &Frontier) -> Result<(), String> {
    let target = path(file);
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_err(|e| e.to_string())?
        .as_nanos();
    let tmp = target.with_extension(format!("frontier.{}.{}.tmp", std::process::id(), nonce));
    let mut output = OpenOptions::new()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(&tmp)
        .map_err(|e| e.to_string())?;
    let bytes = serde_json::to_vec(state).map_err(|e| e.to_string())?;
    output
        .write_all(&bytes)
        .and_then(|_| output.sync_all())
        .map_err(|e| e.to_string())?;
    fs::rename(&tmp, &target).map_err(|e| e.to_string())?;
    fs::File::open(target.parent().ok_or("frontier parent missing")?)
        .and_then(|f| f.sync_all())
        .map_err(|e| e.to_string())
}

/// `job_digest` must bind the exact accepted reservation, prompt and temperature.
/// A missing frontier beside an existing worker snapshot is never recreated.
pub fn reopen<'a>(
    file: &'a Path,
    lease: &LiveLease,
    worker: [u8; 32],
    rate: u64,
    job_digest: [u8; 32],
) -> Result<WorkerJournal<'a>, String> {
    if worker == [0; 32] || job_digest == [0; 32] || rate == 0 {
        return Err("invalid operator job binding".into());
    }
    let present = file.try_exists().map_err(|e| e.to_string())?;
    let state = match fs::symlink_metadata(path(file)) {
        Ok(_) => read(file)?,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound && !present => {
            let s = Frontier {
                version: 1,
                job: job_digest,
                worker,
                rate,
                confirmed: 0,
                intent: None,
            };
            save(file, &s)?;
            s
        }
        Err(e) => return Err(format!("operator frontier unavailable: {e}")),
    };
    if state.job != job_digest || state.worker != worker || state.rate != rate {
        return Err("operator job differs from retained authorization".into());
    }
    if !present {
        if state.confirmed != 0 || state.intent.is_some() {
            return Err("paid worker journal missing".into());
        }
        return Ok(WorkerJournal::Create(file));
    }
    // ResumeAt checks the exact tick on open. With no recorded payment
    // there is no intent to reconcile, so don't read a large pending proof twice.
    if state.intent.is_none() {
        return Ok(WorkerJournal::ResumeAt(file, state.confirmed));
    }
    let mut recovered = PaidWorker::recover(lease, worker, rate, file)?;
    replay_worker(file, state, &mut recovered)?;
    Ok(WorkerJournal::ResumeAt(file, recovered.voucher().tick))
}

// Both cold collection and service restart may encounter either side of
// the journal rename. Never confirm from a frontier or tick number alone.
fn replay(
    file: &Path,
    mut state: Frontier,
    current: u32,
    apply: impl FnOnce(&Intent) -> Result<Option<TabTickFrame>, String>,
) -> Result<TabTickFrame, String> {
    let intent = state
        .intent
        .as_ref()
        .ok_or("worker holds no payment authorization")?;
    if current < state.confirmed || current > intent.tick {
        return Err("worker snapshot rolled back or exceeds authorized frontier".into());
    }
    let paid = apply(intent)?.ok_or("worker holds no paid frame")?;
    if paid.to_wire_bytes().as_slice() != intent.frame.as_slice() {
        return Err("worker did not recover authorized payment".into());
    }
    if state.confirmed != paid.tick {
        state.confirmed = paid.tick;
        save(file, &state)?;
    }
    Ok(paid)
}

fn replay_worker(
    file: &Path,
    state: Frontier,
    worker: &mut PaidWorker<'_>,
) -> Result<TabTickFrame, String> {
    replay(file, state, worker.voucher().tick, |i| {
        worker.reconcile_payment(&i.frame, i.tick, i.digest)?;
        Ok(worker.paid_frame())
    })
}

fn claim_frontier(
    file: &Path,
    worker: [u8; 32],
    rate: u64,
    expected: u32,
) -> Result<Frontier, String> {
    let state = read(file)?;
    if state.worker != worker
        || state.rate != rate
        || state.intent.as_ref().map(|i| i.tick) != Some(expected)
    {
        return Err("operator or retained tick differs from payment authorization".into());
    }
    Ok(state)
}

/// Collect from a resident operator after disconnect. The caller keeps
/// the recovered worker locked until the claim has been durably bound.
pub fn recover_for_claim(
    file: &Path,
    recovered: &mut PaidWorker<'_>,
    worker: [u8; 32],
    rate: u64,
    expected: u32,
) -> Result<TabTickFrame, String> {
    let state = claim_frontier(file, worker, rate, expected)?;
    replay_worker(file, state, recovered)
}

/// Export without a live lease or model. The caller opens the locked
/// recovery-only meter for this journal with the original funded opening.
pub fn recover_for_export(
    file: &Path,
    meter: &mut WorkerMeter,
    worker: [u8; 32],
    rate: u64,
    expected: u32,
) -> Result<TabTickFrame, String> {
    let state = claim_frontier(file, worker, rate, expected)?;
    replay(file, state, meter.voucher().tick, |i| {
        meter
            .acknowledge_confirmed(&i.frame, i.tick, i.digest)
            .map_err(|e| e.to_string())?;
        Ok(meter.paid_frame())
    })
}

/// Both RPC transports validate the payment, persist the authorization,
/// update the worker snapshot and confirm the same tick before replying.
pub fn commit_payment(
    worker: &mut PaidWorker<'_>,
    file: &Path,
    frame: &[u8],
    tick: u32,
    digest: [u8; 32],
) -> Result<bool, String> {
    let changed = worker.reconcile_recorded(frame, tick, digest, || {
        before_payment(file, frame, tick, digest)
    })?;
    after_payment(file, tick)?;
    Ok(changed)
}

pub(super) fn before_payment(
    file: &Path,
    frame: &[u8],
    tick: u32,
    digest: [u8; 32],
) -> Result<(), String> {
    let parsed = TabTickFrame::from_wire_bytes(frame).map_err(|_| "invalid payment frame")?;
    if tick == 0 || parsed.tick != tick {
        return Err("payment tick differs from frame".into());
    }
    let mut state = read(file)?;
    let intent = Intent {
        frame: frame.to_vec(),
        tick,
        digest,
    };
    if state.intent.as_ref() == Some(&intent) {
        return Ok(());
    }
    if state
        .intent
        .as_ref()
        .is_some_and(|i| i.tick > state.confirmed)
        || state.confirmed.checked_add(1) != Some(tick)
    {
        return Err("payment contradicts retained operator authorization".into());
    }
    state.intent = Some(intent);
    save(file, &state)
}
pub(super) fn after_payment(file: &Path, tick: u32) -> Result<(), String> {
    let mut state = read(file)?;
    if state.intent.as_ref().map(|i| i.tick) != Some(tick) {
        return Err("payment confirmation lacks authorization".into());
    }
    if state.confirmed == tick {
        return Ok(());
    }
    state.confirmed = tick;
    save(file, &state)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5_payword::ShieldedPayWordPayer;

    #[test]
    fn cold_export_recovers_validated_payment_once_and_rejects_rollback() {
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("worker");
        let payee = [4; 32];
        let mut payer =
            ShieldedPayWordPayer::new([1; 32], [6; 32], 4, 2, 500, payee, [5; 32]).unwrap();
        let terms = *payer.terms();
        let leaf = terms
            .channel_note([7; 32], 8, &[8; 32], [9; 24])
            .commitment();
        let open = |journal| {
            WorkerMeter::open(
                [6; 32], leaf, [7; 32], payee, 2, terms, &[8; 32], [9; 24], journal,
            )
            .unwrap()
        };
        save(
            &file,
            &Frontier {
                version: 1,
                job: [1; 32],
                worker: payee,
                rate: 2,
                confirmed: 0,
                intent: None,
            },
        )
        .unwrap();
        let mut fresh = open(WorkerJournal::Create(&file));
        let digest = fresh.persist_pending_for_test(23);
        drop(fresh);
        let pending = fs::read(&file).unwrap();
        let mut meter = open(WorkerJournal::Resume(&file));
        let paid = payer.issue_tick(1).unwrap();
        let wire = paid.to_wire_bytes();
        // Interrupt after validation and fsync but before the worker ACK.
        assert!(meter
            .acknowledge_recorded(&wire, 1, digest, || {
                before_payment(&file, &wire, 1, digest)?;
                Err("interrupted".into())
            })
            .is_err());
        drop(meter);
        let mut meter = open(WorkerJournal::Resume(&file));
        assert!(recover_for_export(&file, &mut meter, payee, 2, 2).is_err());
        assert!(recover_for_export(&file, &mut meter, payee, 3, 1).is_err());
        let mut state = read(&file).unwrap();
        state.intent.as_mut().unwrap().digest[0] ^= 1;
        save(&file, &state).unwrap();
        assert!(recover_for_export(&file, &mut meter, payee, 2, 1).is_err());
        assert_eq!(fs::read(&file).unwrap(), pending);
        assert_eq!(read(&file).unwrap().confirmed, 0);
        state.intent.as_mut().unwrap().digest = digest;
        save(&file, &state).unwrap();
        assert!(recover_for_export(&file, &mut meter, payee, 2, 1).unwrap() == paid);
        assert_eq!(read(&file).unwrap().confirmed, 1);
        drop(meter);
        let mut meter = open(WorkerJournal::Resume(&file));
        assert!(recover_for_export(&file, &mut meter, payee, 2, 1).unwrap() == paid);
        assert_eq!(meter.accepted_tokens(), &[23]);
        drop(meter);
        fs::write(&file, &pending).unwrap();
        let mut stale = open(WorkerJournal::Resume(&file));
        assert!(recover_for_export(&file, &mut stale, payee, 2, 1).is_err());
        assert_eq!(fs::read(&file).unwrap(), pending);
    }

    #[test]
    fn durable_intent_survives_ack_loss_and_rejects_conflicting_retry() {
        let dir = std::env::temp_dir().join(format!(
            "operator-frontier-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&dir).unwrap();
        let file = dir.join("worker");
        save(
            &file,
            &Frontier {
                version: 1,
                job: [1; 32],
                worker: [2; 32],
                rate: 3,
                confirmed: 0,
                intent: None,
            },
        )
        .unwrap();
        let mut payer =
            ShieldedPayWordPayer::new([1; 32], [2; 32], 3, 3, 100, [3; 32], [4; 32]).unwrap();
        let first = payer.issue_tick(1).unwrap().to_wire_bytes();
        before_payment(&file, &first, 1, [5; 32]).unwrap();
        // Reopening the independently persisted intent does not infer an ACK.
        let interrupted = read(&file).unwrap();
        assert_eq!(interrupted.confirmed, 0);
        assert_eq!(interrupted.intent.unwrap().frame, first);
        before_payment(&file, &first, 1, [5; 32]).unwrap();
        assert!(before_payment(&file, &first, 1, [6; 32]).is_err());
        assert!(after_payment(&file, 2).is_err());
        after_payment(&file, 1).unwrap();
        after_payment(&file, 1).unwrap();
        assert_eq!(read(&file).unwrap().confirmed, 1);
        let second = payer.issue_tick(2).unwrap().to_wire_bytes();
        before_payment(&file, &second, 2, [7; 32]).unwrap();
        assert!(before_payment(&file, &first, 1, [5; 32]).is_err());
        assert!(before_payment(&file, &second, 3, [7; 32]).is_err());
        after_payment(&file, 2).unwrap();
        assert_eq!(read(&file).unwrap().confirmed, 2);
        fs::remove_dir_all(dir).unwrap();
    }
}
