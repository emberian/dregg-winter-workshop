//! Real private transfers, including a holder death and a roster change.
use super::node;
use serde_json::Value;
use std::{
    fs::{self, File},
    io::{Read, Write},
    os::unix::fs::{FileExt, MetadataExt, OpenOptionsExt},
    path::{Path, PathBuf},
    process::{Child, Command, Stdio},
    thread,
    time::{Duration, Instant},
};

const BLOCK: u64 = 128 * 1024;

struct Holder(Child);

impl Drop for Holder {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn serve(host: &Path, archive: &Path, roster: &Path, pin: &str) -> Holder {
    // Read the child's flushed readiness line without a blocking pipe.
    let ready = tempfile::tempfile().unwrap();
    let mut holder = Holder(
        node()
            .args(["audit-serve", "127.0.0.1:0"])
            .arg(host)
            .arg(archive)
            .arg(roster)
            .stdin(Stdio::null())
            .stdout(ready.try_clone().unwrap())
            .spawn()
            .unwrap(),
    );
    let deadline = Instant::now() + Duration::from_secs(30);
    let mut buf = [0; 128];
    loop {
        assert!(
            holder.0.try_wait().unwrap().is_none(),
            "holder exited during startup"
        );
        let n = ready.read_at(&mut buf, 0).unwrap();
        if buf[..n].ends_with(b"\n") {
            assert!(
                &buf[..n - 1] == pin.as_bytes(),
                "holder pin differs from producer"
            );
            return holder;
        }
        assert!(Instant::now() < deadline, "holder startup timed out");
        thread::sleep(Duration::from_millis(20));
    }
}

fn run(cmd: &mut Command, expected: i32) -> Vec<u8> {
    let out = cmd.output().unwrap();
    assert_eq!(
        out.status.code(),
        Some(expected),
        "unexpected audit command exit"
    );
    if expected != 0 {
        assert!(out.stdout.is_empty(), "failed transfer printed a result");
    }
    out.stdout
}

fn identity(state: &Path) -> String {
    let id = run(node().arg("audit-identity").arg(state), 0);
    let id = String::from_utf8(id).unwrap();
    assert_eq!(id.split_whitespace().count(), 1);
    id.trim().to_owned()
}

fn fetch(state: &Path, provider: &Path, pin: &str, dest: &Path) -> Command {
    let mut cmd = node();
    cmd.arg("audit-fetch")
        .arg(state)
        .arg(provider)
        .arg(pin)
        .arg(dest);
    cmd
}

fn part(dest: &Path) -> PathBuf {
    dest.with_extension("owp.part")
}

fn private(path: &Path) -> fs::Metadata {
    let meta = path.symlink_metadata().unwrap();
    assert!(meta.is_file());
    assert_eq!(meta.mode() & 0o777, 0o600);
    assert_eq!(meta.nlink(), 1);
    meta
}

pub(super) fn transfer(base: &Path, archive: &Path, proved: &Value) -> [PathBuf; 2] {
    let pin = proved["pin"].as_str().unwrap();
    let size = private(archive).len();
    assert!(size > 3 * BLOCK);
    let host = base.join("host");
    let provider = host.join("provider");
    let roster = base.join("allowed");
    let [alice, bob, unlisted] = ["alice", "bob", "unlisted"].map(|p| base.join(p));
    let [a, b, c] = [&alice, &bob, &unlisted].map(|state| {
        let id = identity(state);
        assert!(
            identity(state) == id,
            "re-export changed the reader identity"
        );
        id
    });
    assert!(a != b && a != c && b != c);
    let both = format!("{a}\n{b}\n");
    fs::write(&roster, &both).unwrap();
    let start = || serve(&host, archive, &roster, pin);
    let first = base.join("first.owp");
    let second = base.join("second.owp");
    let partial = part(&first);
    let mut wrong_pin = bs58::decode(pin).into_vec().unwrap();
    wrong_pin[0] ^= 1;
    let wrong_pin = bs58::encode(wrong_pin).into_string();

    let holder = start();
    let route = fs::read_to_string(&provider).unwrap();
    let (_, addr) = route.split_once('@').unwrap();
    assert!(route.starts_with("iroh://") && addr.starts_with("127.0.0.1:"));
    let different = base.join("other-provider");
    fs::write(&different, format!("iroh://{c}@{addr}")).unwrap();
    for (state, peer, expected, name) in [
        (&unlisted, &provider, pin, "unlisted.owp"),
        (&alice, &different, pin, "wrong-peer.owp"),
        (&bob, &provider, wrong_pin.as_str(), "wrong-pin.owp"),
    ] {
        let denied = base.join(name);
        run(&mut fetch(state, peer, expected, &denied), 1);
        assert!(!denied.exists() && !part(&denied).exists());
    }

    let cut = |state: &Path, dest: &Path, blocks: u64| {
        run(
            fetch(state, &provider, pin, dest).env("DREGG_CUT_AUDIT_BLOCK", blocks.to_string()),
            76,
        );
        assert!(!dest.exists());
        assert_eq!(private(&part(dest)).len(), blocks * BLOCK);
        let mut prefix = vec![0; (blocks * BLOCK) as usize];
        File::open(archive)
            .unwrap()
            .read_exact(&mut prefix)
            .unwrap();
        assert!(fs::read(part(dest)).unwrap() == prefix);
        prefix
    };
    let mut held = cut(&alice, &first, 3);
    drop(holder); // SIGKILL while the first reader has only a prefix.
    run(node().arg("audit-identity").arg(&host), 1);
    assert!(identity(&alice) == a, "lost reader identity at restart");

    fs::write(&roster, format!("{b}\n")).unwrap();
    {
        let _holder = start();
        assert!(fs::read_to_string(&provider).unwrap() == route);
        run(&mut fetch(&alice, &provider, pin, &first), 1);
        assert!(!first.exists() && fs::read(&partial).unwrap() == held);
        cut(&bob, &second, 1);
    }

    let resume = |state: &Path, dest: &Path, offset: u64| {
        let bytes = run(&mut fetch(state, &provider, pin, dest), 0);
        let info: Value = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(info["archive_bytes"], size);
        assert_eq!(info["resumed_bytes"], offset);
        assert_eq!(info["received_bytes"], size - offset);
        assert_eq!(info["frames"], 97);
        assert!(info["pin"] == pin);
        assert_eq!(private(dest).len(), size);
        assert!(!part(dest).exists());
        assert!(fs::read(dest).unwrap() == fs::read(archive).unwrap());
    };
    fs::write(&roster, &both).unwrap();
    {
        let _holder = start();
        assert!(fs::read_to_string(&provider).unwrap() == route);
        let damaged = base.join("damaged.owp");
        *held.last_mut().unwrap() ^= 1;
        File::options()
            .write(true)
            .create_new(true)
            .mode(0o600)
            .open(part(&damaged))
            .unwrap()
            .write_all(&held)
            .unwrap();
        run(&mut fetch(&alice, &provider, pin, &damaged), 1);
        assert!(!damaged.exists() && fs::read(part(&damaged)).unwrap() == held);
        thread::scope(|s| {
            s.spawn(|| resume(&alice, &first, 3 * BLOCK));
            s.spawn(|| resume(&bob, &second, BLOCK));
        });
    }
    // Require a matching pin before accepting an existing offline destination.
    let original = private(&first).ino();
    run(&mut fetch(&alice, &provider, &wrong_pin, &first), 1);
    resume(&alice, &first, size);
    assert_eq!(private(&first).ino(), original);
    [first, second]
}
