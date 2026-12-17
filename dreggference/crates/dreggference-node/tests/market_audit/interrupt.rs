//! Failure checks against a real, freshly produced OWP1 archive.
use super::{model, node};
use std::{
    collections::BTreeSet,
    fs,
    io::{self, Seek, SeekFrom, Write},
    os::unix::{fs::MetadataExt, process::CommandExt},
    path::{Path, PathBuf},
    process::Command,
};

fn refused(command: &mut Command, expected: &str) {
    let out = command.output().unwrap();
    assert_eq!(out.status.code(), Some(1), "expected {expected}");
    assert!(out.stdout.is_empty(), "released output on failure");
    let error = String::from_utf8_lossy(&out.stderr);
    assert!(error.contains(expected), "expected {expected}, got {error}");
}

fn entries(base: &Path) -> BTreeSet<PathBuf> {
    fs::read_dir(base)
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect()
}

pub(super) fn check(base: &Path, requests: &Path, archive: &Path) {
    let raw = fs::read(archive).unwrap();
    let mut frames = Vec::new();
    let mut rest = raw.as_slice();
    while !rest.is_empty() {
        let length = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
        let (frame, tail) = rest.split_at(4 + length);
        assert!(length >= 52 && frame[4..].starts_with(b"OWP1"));
        frames.push(frame);
        rest = tail;
    }
    assert_eq!(frames.len(), 97);

    // Give only the producer a file-size limit partway through frame two.
    // Ignore SIGXFSZ so write returns EFBIG and temporary-file cleanup runs.
    let before = entries(base);
    let incomplete = base.join("incomplete.owp");
    assert!(!before.contains(&incomplete));
    let mut producer = node();
    producer
        .arg("audit-prove")
        .arg(model())
        .arg(requests)
        .arg(&incomplete);
    let limit = (frames[0].len() + 17) as libc::rlim_t;
    // SAFETY: only async-signal-safe system calls in the forked child.
    unsafe {
        producer.pre_exec(move || {
            let size = libc::rlimit {
                rlim_cur: limit,
                rlim_max: limit,
            };
            if libc::signal(libc::SIGXFSZ, libc::SIG_IGN) == libc::SIG_ERR
                || libc::setrlimit(libc::RLIMIT_FSIZE, &size) != 0
            {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    refused(&mut producer, &format!("os error {}", libc::EFBIG));
    assert_eq!(
        entries(base),
        before,
        "partial or temporary archive left behind"
    );

    let original = fs::File::open(archive).unwrap();
    refused(
        node()
            .arg("audit-prove")
            .arg(model())
            .arg(requests)
            .arg(archive),
        "audit archive already exists",
    );
    assert_eq!(
        original.metadata().unwrap().ino(),
        fs::metadata(archive).unwrap().ino()
    );
    assert!(
        fs::read(archive).unwrap() == raw,
        "original archive changed"
    );

    // Permute complete frames with identical OWP1 dimensions. The decoder
    // should accept both shapes and the proof verifier should reject the swap.
    let (a, b) = (1..frames.len())
        .find_map(|b| {
            (0..b)
                .find(|&a| frames[a][4..24] == frames[b][4..24])
                .map(|a| (a, b))
        })
        .expect("expected a repeated projection shape");
    let mut changed = tempfile::NamedTempFile::new_in(base).unwrap();
    let reject = |path: &Path, expected: &str| {
        refused(
            node()
                .arg("audit-verify")
                .arg(model())
                .arg(requests)
                .arg(path),
            expected,
        );
    };
    frames.swap(a, b);
    for frame in frames {
        changed.write_all(frame).unwrap();
    }
    reject(changed.path(), &format!("verify projection {a}:"));

    // Keep all dimensions and lengths intact, changing one weight digest bit.
    changed.rewind().unwrap();
    changed.write_all(&raw).unwrap();
    changed.seek(SeekFrom::Start(24)).unwrap();
    changed.write_all(&[raw[24] ^ 1]).unwrap();
    reject(changed.path(), "verify projection 0:");

    changed.seek(SeekFrom::Start(24)).unwrap();
    changed.write_all(&raw[24..25]).unwrap();
    changed.seek(SeekFrom::End(0)).unwrap();
    changed.write_all(b"!").unwrap();
    reject(changed.path(), "trailing open-weight data");
}
