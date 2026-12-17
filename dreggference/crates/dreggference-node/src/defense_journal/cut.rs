//! Process interruption of the existing 8192-frame fixture. Linux only.
//! This checks published bytes across replacement, not power-loss durability.
//! Run each ignored test against a private filesystem with enough room.
//! Scratch is retained, including on failure, for independent inspection.
use super::SEGMENT_HEADER_BYTES;
use std::fs::{self, File};
use std::io::Read;
use std::os::unix::fs::MetadataExt;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

const FIXTURE: &str = "defense_journal::tests::measure_defense_compaction";
const COUNT: usize = 8192;

struct Running(Child);
impl Drop for Running {
    fn drop(&mut self) {
        if self.0.try_wait().ok().flatten().is_none() {
            let _ = self.0.kill();
        }
        let _ = self.0.wait();
    }
}

fn staging(path: &Path) -> Vec<PathBuf> {
    fs::read_dir(path.parent().unwrap())
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| {
            p.file_name()
                .unwrap()
                .to_string_lossy()
                .starts_with(".defense-compact-")
        })
        .collect()
}

fn wait_for<T>(
    child: &mut Child,
    deadline: Instant,
    what: &str,
    mut read: impl FnMut() -> Option<T>,
) -> T {
    loop {
        // A completed fixture could have cleaned up its private directory.
        // Never accept a later state after missing the interruption window.
        assert!(
            child.try_wait().unwrap().is_none(),
            "fixture ended before {what}"
        );
        assert!(Instant::now() < deadline, "missed {what}");
        if let Some(value) = read() {
            return value;
        }
        thread::sleep(Duration::from_micros(500));
    }
}

fn published(root: &Path) -> Option<PathBuf> {
    let paths: Vec<_> = fs::read_dir(root)
        .unwrap()
        .map(|e| e.unwrap().path().join("worker.defenses"))
        .filter(|p| p.is_file())
        .collect();
    assert!(paths.len() <= 1, "more than one fixture journal");
    paths.into_iter().next()
}

fn interrupt(after: bool) {
    let scratch = tempfile::Builder::new()
        .prefix("defense-cut-")
        .tempdir()
        .unwrap()
        .keep();
    let root = fs::canonicalize(scratch).unwrap();
    eprintln!("interruption scratch retained at {}", root.display());
    let log = File::create(root.join("fixture.log")).unwrap();
    let mut running = Running(
        Command::new(std::env::current_exe().unwrap())
            .args(["--exact", FIXTURE, "--ignored", "--nocapture"])
            .env("TMPDIR", &root)
            .stdin(Stdio::null())
            .stdout(Stdio::from(log.try_clone().unwrap()))
            .stderr(Stdio::from(log))
            .spawn()
            .unwrap(),
    );
    let deadline = Instant::now() + Duration::from_secs(120);
    let path = wait_for(&mut running.0, deadline, "journal creation", || {
        published(&root)
    });
    let mut original = File::open(&path).unwrap();
    let inode = original.metadata().unwrap().ino();
    wait_for(&mut running.0, deadline, "temporary staging file", || {
        (!staging(&path).is_empty()).then_some(())
    });
    if after {
        wait_for(&mut running.0, deadline, "atomic replacement", || {
            (fs::metadata(&path).unwrap().ino() != inode).then_some(())
        });
    }
    running.0.kill().unwrap();
    let status = running.0.wait().unwrap();
    assert_eq!(status.signal(), Some(9), "fixture must die from SIGKILL");
    let mut before = Vec::new();
    original.read_to_end(&mut before).unwrap();
    assert!(before.len() > SEGMENT_HEADER_BYTES);
    let body = before.len() - SEGMENT_HEADER_BYTES;
    assert_eq!(body % COUNT, 0, "complete equal-width fixture required");
    let width = body / COUNT;
    assert!(width > 36);
    for frame in before[SEGMENT_HEADER_BYTES..].chunks_exact(width) {
        let payload = u32::from_le_bytes(frame[..4].try_into().unwrap()) as usize;
        assert_eq!(payload + 36, width, "fixture frame size");
    }
    let expected = if after {
        let mut kept = before[..SEGMENT_HEADER_BYTES].to_vec();
        for frame in before[SEGMENT_HEADER_BYTES..]
            .chunks_exact(width)
            .skip(1)
            .step_by(2)
        {
            kept.extend_from_slice(frame);
        }
        kept
    } else {
        before
    };
    let actual = fs::read(&path).unwrap();
    assert_eq!(actual.len(), expected.len(), "replacement window missed");
    assert!(
        actual == expected,
        "published bytes differ from exact surviving frames"
    );
    assert_eq!(
        fs::metadata(&path).unwrap().ino() != inode,
        after,
        "replacement timing did not match requested side"
    );
    eprintln!(
        "{}: {} exact published bytes, {} temporary files",
        if after {
            "after rename"
        } else {
            "during staging"
        },
        actual.len(),
        staging(&path).len()
    );
}

#[test]
#[ignore = "kills an 8192-frame private journal fixture; retain scratch; process failure only"]
fn during_staging() {
    interrupt(false);
}

#[test]
#[ignore = "kills an 8192-frame private journal fixture; retain scratch; process failure only"]
fn after_rename() {
    interrupt(true);
}
