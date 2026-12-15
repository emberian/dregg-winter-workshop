//! Single writer for public status. A failed publication never becomes a
//! rejected payment. Consumers must expire stale snapshots on their own.
use super::ServiceStatus;
use crate::slot_clock::SlotClock;
use std::{
    path::{Path, PathBuf},
    sync::{mpsc, Arc, Mutex},
    thread::{self, JoinHandle},
    time::Duration,
};

struct Snapshot {
    status: ServiceStatus,
    clock: Option<SlotClock>,
    expiry: u64,
}

impl Snapshot {
    fn publish(&self, path: &Path) {
        let mut status = self.status;
        if self
            .clock
            .as_ref()
            .is_some_and(|clock| clock.now() >= self.expiry)
        {
            status.ready = false;
            status.phase = "expired";
        }
        let _ = status.publish(path);
    }
}

pub(super) struct Heartbeat {
    state: Arc<Mutex<Snapshot>>,
    path: PathBuf,
    stop: mpsc::Sender<()>,
    worker: Option<JoinHandle<()>>,
}

impl Heartbeat {
    pub fn configured(outbox: &Path, status: ServiceStatus, expiry: u64) -> Option<Self> {
        let path = PathBuf::from(std::env::var_os("DREGG_INFERENCE_STATUS")?);
        if !path.is_absolute() {
            return None;
        }
        // A misconfigured status sink must never replace the payment journal.
        let mut lock = outbox.as_os_str().to_owned();
        lock.push(".lock");
        if let Ok(dest) = path.canonicalize() {
            if [outbox, Path::new(&lock)]
                .iter()
                .any(|p| p.canonicalize().ok().as_ref() == Some(&dest))
            {
                return None;
            }
        }
        Self::start(path, status, expiry, Duration::from_secs(15))
    }

    fn start(path: PathBuf, status: ServiceStatus, expiry: u64, period: Duration) -> Option<Self> {
        let state = Arc::new(Mutex::new(Snapshot {
            status,
            clock: None,
            expiry,
        }));
        let (stop, rx) = mpsc::channel();
        let shared = Arc::clone(&state);
        let dest = path.clone();
        let worker = thread::Builder::new()
            .name("inference-status".into())
            .spawn(move || {
                while let Err(mpsc::RecvTimeoutError::Timeout) = rx.recv_timeout(period) {
                    shared
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .publish(&dest);
                }
            })
            .ok()?;
        let heartbeat = Self {
            state,
            path,
            stop,
            worker: Some(worker),
        };
        heartbeat.update(status, None);
        Some(heartbeat)
    }

    pub fn update(&self, status: ServiceStatus, observed_slot: Option<u64>) {
        let mut state = self.state.lock().unwrap_or_else(|e| e.into_inner());
        state.status = status;
        if let Some(slot) = observed_slot {
            if let Some(clock) = &state.clock {
                clock.observe(slot)
            } else {
                state.clock = Some(SlotClock::wall(slot));
            }
        }
        state.publish(&self.path);
    }
}

impl Drop for Heartbeat {
    fn drop(&mut self) {
        let _ = self.stop.send(());
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
        let mut status = self.state.lock().unwrap_or_else(|e| e.into_inner()).status;
        status.ready = false;
        status.phase = "offline";
        let _ = status.publish(&self.path);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn heartbeat_republishes_and_goes_offline_on_drop() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("status.json");
        let read =
            || serde_json::from_slice::<serde_json::Value>(&std::fs::read(&path).unwrap()).unwrap();
        let status = ServiceStatus {
            ready: true,
            phase: "ready",
            verified_ticks: 1,
            max_ticks: 5,
        };
        let beat = Heartbeat::start(path.clone(), status, 500, Duration::from_millis(20)).unwrap();
        assert_eq!(read()["ready"], true);
        std::fs::remove_file(&path).unwrap();
        for _ in 0..100 {
            if path.exists() {
                break;
            }
            thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(read()["verified_ticks"], 1);
        beat.update(status, Some(500));
        assert_eq!(read()["phase"], "expired");
        // An ACK without a slot observation arrives after expiry.
        beat.update(
            ServiceStatus {
                verified_ticks: 2,
                ..status
            },
            None,
        );
        assert_eq!(read()["verified_ticks"], 2);
        assert_eq!(read()["phase"], "expired");
        assert_eq!(read()["ready"], false);
        drop(beat);
        assert_eq!(read()["phase"], "offline");
        assert_eq!(read()["ready"], false);
    }
}
