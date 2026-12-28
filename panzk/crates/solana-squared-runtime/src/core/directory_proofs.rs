// SPDX-License-Identifier: AGPL-3.0-or-later
//! One speculative program call. Closing a leg always needs its predecessor's
//! child, but proving an edit only needs that edit's already checked claim.

use super::{FOLD_MEMORY, Inside, closing};
use closing::directory::{DirectoryWork, DirectoryWorkKind};
use dsig_field::{par, watchdog};
use std::sync::{Mutex, OnceLock, mpsc};

/// Count only clean inactive file pages as reclaimable. Charge all
/// dirty, writeback and shared pages even when they are on other lists.
fn working_set(used: u64, stat: &str) -> u64 {
    let field = |key: &str| stat.lines().find_map(|line| {
        let (k, n) = line.split_once(' ')?;
        (k == key).then(|| n.parse::<u64>().ok()).flatten()
    });
    let reclaimable = field("inactive_file").and_then(|inactive| {
        ["file_dirty", "file_writeback", "shmem"].into_iter()
            .try_fold(inactive, |free, key| Some(free.saturating_sub(field(key)?)))
    }).unwrap_or(0);
    used.checked_sub(reclaimable).unwrap_or(used)
}

/// Free space for optional overlap, including enclosing cgroups. Unknown
/// capacity leaves the ordinary single-proof schedule in effect.
fn memory_available() -> Option<u64> {
    let info = std::fs::read_to_string("/proc/meminfo").ok()?;
    let kb = info.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.trim().strip_suffix(" kB")?.parse::<u64>().ok())?;
    let mut available = kb.checked_mul(1024)?;
    let groups = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    let group = groups.lines().find_map(|l| l.strip_prefix("0::/"))?;
    let root = std::path::Path::new("/sys/fs/cgroup");
    let here = root.join(group);
    for path in here.ancestors().take_while(|p| p.starts_with(root)) {
        // The host's cgroup root has no memory controller files. A
        // container's visible root can still have its own finite cap.
        if path == root && !path.join("memory.max").exists() { break; }
        for file in ["memory.max", "memory.high"] {
            let limit = std::fs::read_to_string(path.join(file)).ok()?;
            if limit.trim() != "max" {
                let used = std::fs::read_to_string(path.join("memory.current")).ok()?;
                let stat = std::fs::read_to_string(path.join("memory.stat")).unwrap_or_default();
                let live = working_set(used.trim().parse().ok()?, &stat);
                available = available.min(limit.trim().parse::<u64>().ok()?.saturating_sub(live));
            }
        }
    }
    Some(available)
}

/// The pool is shared by both proofs. Never add a thread or recursively
/// speculate from the second proof. Keep one fold's allowance per proof.
fn budget(threads: usize, free: Option<u64>) -> Result<(), &'static str> {
    if threads < 4 { return Err("fewer than four threads"); }
    if free.ok_or("memory limit unknown")? < 2 * FOLD_MEMORY { return Err("insufficient memory headroom"); }
    Ok(())
}

fn consecutive(first: closing::Place, second: closing::Place) -> bool {
    first.inst == second.inst && first.key == second.key && first.slot == second.slot
        && first.nonce.checked_add(1) == Some(second.nonce)
}

pub(crate) fn next_edit<'a>(
    at: usize, work: &DirectoryWork, next: Option<&Inside<'a>>,
) -> Option<(usize, &'a DirectoryWork)> {
    let Inside::Directory(other, next) = next? else { return None };
    // Only the two general receivers are expensive. Leave seals, direct
    // clocks, Studio and every other program on their normal path.
    (work.kind() == DirectoryWorkKind::Edit && next.kind() == DirectoryWorkKind::Edit
        && at.checked_add(1) == Some(*other) && consecutive(work.place(), next.place()))
        .then_some((*other, *next))
}

/// Dispatch two tasks on the existing pool. An idle worker may take the
/// lookahead once. If none takes it before the caller finishes, return None
/// and let the loop prove the next leg at its own position.
///
/// Lease hooks are thread-local. While waiting for this job's helper, relay
/// only actual work pulses. No timer, unrelated proof or spin loop reports
/// progress. Dropping the sender also wakes the caller on unwind.
fn alongside<A: Send + Sync, B: Send + Sync>(
    current: impl Fn() -> A + Sync, next: impl Fn() -> B + Sync,
) -> (A, Option<B>) {
    let caller = std::thread::current().id();
    let (send, receive) = mpsc::sync_channel(1);
    let (offer, progress) = (Mutex::new(Some(send)), Mutex::new(receive));
    let (result, ready) = (OnceLock::new(), OnceLock::new());
    par::for_each_worker(2, |_| {
        if std::thread::current().id() == caller {
            result.get_or_init(&current);
            drop(offer.lock().unwrap().take());
            for () in progress.lock().unwrap().iter() {
                watchdog::pulse();
            }
        } else {
            let Some(tx) = offer.lock().unwrap().take() else { return };
            ready.get_or_init(|| watchdog::scope(move || { let _ = tx.try_send(()); }, &next));
        }
    });
    // A very short helper may have claimed both task indices.
    (result.into_inner().unwrap_or_else(current), ready.into_inner())
}

fn reserve(gpu: bool) -> Result<std::sync::MutexGuard<'static, ()>, &'static str> {
    static SLOT: Mutex<()> = Mutex::new(());
    if gpu { return Err("GPU"); }
    let slot = SLOT.try_lock().map_err(|_| "overlap slot unavailable")?;
    budget(par::threads(), memory_available())?;
    Ok(slot)
}

pub(super) fn schedule<A: Send + Sync, B: Send + Sync>(
    gpu: bool, current: impl Fn() -> A + Sync, next: impl Fn() -> B + Sync,
) -> (A, Option<B>) {
    let _slot = match reserve(gpu) {
        Ok(slot) => slot,
        Err(reason) => {
            eprintln!("[prover] adjacent directory edits serial ({reason})");
            return (current(), None);
        }
    };
    // Even with capacity, the caller may finish before a helper takes the
    // offer. Only report a pickup from the task that actually took it.
    let pair = alongside(current, || {
        eprintln!("[prover] worker took the next directory edit");
        next()
    });
    if pair.1.is_none() {
        eprintln!("[prover] adjacent directory edits serial (no helper took the offer)");
    }
    pair
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    #[test]
    fn only_adjacent_edits_and_spare_capacity() {
        let a = closing::Place { inst: [1; 4], key: [2; 4], slot: 5, nonce: 7, tx: [3; 4] };
        let b = closing::Place { nonce: 8, tx: [4; 4], ..a };
        assert!(consecutive(a, b));
        for wrong in [a, closing::Place { key: [3; 4], ..b }, closing::Place { inst: [4; 4], ..b },
            closing::Place { slot: 6, ..b }, closing::Place { nonce: 9, ..b }] {
            assert!(!consecutive(a, wrong));
        }
        assert!(!consecutive(closing::Place { nonce: u64::MAX, ..a }, closing::Place { nonce: 0, ..b }));
        let enough = Some(2 * FOLD_MEMORY);
        assert_eq!(budget(4, enough), Ok(()));
        assert_eq!(budget(8, enough), Ok(()));
        assert_eq!(budget(3, enough), Err("fewer than four threads"));
        assert_eq!(budget(1, enough), Err("fewer than four threads"));
        assert_eq!(budget(8, None), Err("memory limit unknown"));
        assert_eq!(budget(8, Some(2 * FOLD_MEMORY - 1)), Err("insufficient memory headroom"));
        assert_eq!(budget(4, Some(16 << 30)), Err("insufficient memory headroom"));
        assert_eq!(reserve(true).unwrap_err(), "GPU");
        assert_eq!(schedule(true, || 17, || panic!("GPU speculated")), (17, None::<()>));
    }

    #[test]
    fn keep_charged_pages_in_the_budget() {
        let stat = "inactive_file 100\nfile_dirty 12\nfile_writeback 8\nshmem 20";
        assert_eq!(working_set(300, stat), 240);
        assert_eq!(working_set(300, "inactive_file 100"), 300);
        assert_eq!(working_set(300, &stat.replace("shmem 20", "shmem 130")), 300);
    }

    #[test]
    fn one_helper_or_serial_and_ordered_results() {
        let first = AtomicUsize::new(0);
        let second = AtomicUsize::new(0);
        let later = || {
            second.fetch_add(1, Relaxed);
            watchdog::pulse();
            Err::<(), _>("second")
        };
        let (a, b) = alongside(|| {
            first.fetch_add(1, Relaxed);
            Err::<(), _>("first")
        }, later);
        assert_eq!(a, Err("first"));
        assert_eq!(b.unwrap_or_else(later), Err("second"));
        assert_eq!((first.load(Relaxed), second.load(Relaxed)), (1, 1));
    }
}
