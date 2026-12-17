// SPDX-License-Identifier: AGPL-3.0-or-later
//! Linux standby for an existing devnet relay. Wait for its process to exit
//! even if it stops answering HTTP. Never create a ledger or a signing key.
#[cfg(not(target_os = "linux"))]
fn main() {
    eprintln!("relay-guard requires Linux pidfds");
    std::process::exit(78);
}

#[cfg(target_os = "linux")]
fn main() {
    if let Err(error) = linux::run() {
        eprintln!("Relay guard stopped: {error}");
        // A changed deployment requires a new operator pin. Transient OS
        // errors (e.g. a listener being released) can be retried by systemd.
        std::process::exit(if error.kind() == std::io::ErrorKind::InvalidData {
            78
        } else {
            1
        });
    }
}

#[cfg(target_os = "linux")]
mod linux {
    use sha2::{Digest, Sha256};
    use std::{
        env,
        fs::{self, File, OpenOptions},
        io::{self, Error, ErrorKind, Write},
        net::TcpListener,
        os::{
            fd::{AsRawFd, FromRawFd, OwnedFd},
            unix::{fs::MetadataExt, fs::OpenOptionsExt, process::CommandExt},
        },
        path::Path,
        process::{self, Command},
        time::Duration,
    };
    use tempfile::NamedTempFile;

    const NAME: &str = "dreggfi-devnetd";

    fn refuse(reason: &str) -> Error {
        Error::new(ErrorKind::InvalidData, reason)
    }

    // Keep the service's sha256sum precheck. Capture the approved hash once
    // before waiting, then compare the open file again at takeover.
    fn approved_pin(root: &Path) -> io::Result<String> {
        let mut pin = None;
        for line in fs::read_to_string(root.join("relay.sha256"))?.lines() {
            let Some((hash, name)) = line.split_once(' ') else {
                continue;
            };
            let Some(file) = name.strip_prefix([' ', '*']) else {
                continue;
            };
            if root.join(file) != root.join(NAME) {
                continue;
            }
            if pin.is_some() || hash.len() != 64 || !hash.bytes().all(|c| c.is_ascii_hexdigit()) {
                return Err(refuse("ambiguous or invalid relay pin"));
            }
            pin = Some(hash.to_ascii_lowercase());
        }
        pin.ok_or_else(|| refuse("relay.sha256 must pin dreggfi-devnetd"))
    }

    fn installed(root: &Path, pin: &str, key: &Path) -> io::Result<File> {
        let mut bin =
            File::open(root.join(NAME)).map_err(|_| refuse("missing relay executable"))?;
        let meta = bin.metadata()?;
        if !meta.is_file() || meta.mode() & 0o111 == 0 {
            return Err(refuse("missing relay executable"));
        }
        let mut hash = Sha256::new();
        io::copy(&mut bin, &mut hash)?;
        if hex::encode(hash.finalize()) != pin {
            return Err(refuse("relay executable changed, review the installation"));
        }
        for name in [
            root.join("pool/ledger.json"),
            root.join("pool/config.json"),
            key.to_owned(),
        ] {
            if !name.metadata().is_ok_and(|m| m.is_file() && m.len() > 0) {
                return Err(refuse("incomplete deployment directory"));
            }
        }
        Ok(bin)
    }

    // The inherited lock is authoritative. A named predecessor must also
    // be inspectable. Unrelated same-UID jobs can hide their executable.
    fn inspected<T>(entry: io::Result<Option<T>>, known: bool) -> io::Result<Option<T>> {
        match entry {
            Err(e) if matches!(e.raw_os_error(), Some(libc::ENOENT | libc::ESRCH)) => Ok(None),
            Err(e) if !known && e.kind() == ErrorKind::PermissionDenied => Ok(None),
            other => other,
        }
    }

    fn owners(bin: &File, predecessor: Option<i32>) -> io::Result<Vec<i32>> {
        let expected = bin.metadata()?;
        let uid = fs::metadata("/proc/self")?.uid();
        let mut pids = Vec::new();
        for item in fs::read_dir("/proc")? {
            let item = item?;
            let Ok(pid) = item.file_name().to_string_lossy().parse::<i32>() else {
                continue;
            };
            let file = item.metadata().and_then(|meta| {
                if meta.uid() != uid {
                    return Ok(None);
                }
                fs::metadata(item.path().join("exe")).map(Some)
            });
            if let Some(actual) = inspected(file, predecessor == Some(pid))? {
                if (expected.dev(), expected.ino()) == (actual.dev(), actual.ino()) {
                    pids.push(pid)
                }
            }
        }
        Ok(pids)
    }

    fn wait_for_exit(pid: i32, bin: &File) -> io::Result<()> {
        // SAFETY: pidfd_open takes only a process number and a flags word.
        let raw = unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0) };
        if raw < 0 {
            let err = Error::last_os_error();
            if err.raw_os_error() == Some(libc::ESRCH) {
                return Ok(());
            }
            return Err(err);
        }
        // SAFETY: a successful pidfd_open returns a fresh owned descriptor.
        let fd = unsafe { OwnedFd::from_raw_fd(raw as i32) };
        // Exclude PID reuse between enumeration and acquisition of the pidfd.
        if !owners(bin, Some(pid))?.contains(&pid) {
            return Ok(());
        }
        eprintln!("Watching existing relay PID {pid}");
        let mut entry = libc::pollfd {
            fd: fd.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        loop {
            // SAFETY: one initialized pollfd, exclusively borrowed for the call.
            if unsafe { libc::poll(&mut entry, 1, -1) } > 0 {
                if entry.revents & (libc::POLLIN | libc::POLLHUP) != 0 {
                    return Ok(());
                }
                return Err(Error::other("relay exit wait failed"));
            }
            let err = Error::last_os_error();
            if err.kind() != ErrorKind::Interrupted {
                return Err(err);
            }
        }
    }

    fn claim(root: &Path) -> io::Result<File> {
        let lock = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .mode(0o600)
            .open(root.join(".relay.lock"))?;
        lock.try_lock()?;
        Ok(lock)
    }

    fn handoff(
        root: &Path,
        pin: &str,
        key: &Path,
        bind: &str,
        lock: &File,
    ) -> io::Result<(File, Command)> {
        let bin = installed(root, pin, key)?;
        if approved_pin(root)? != pin {
            return Err(refuse("relay approval changed during standby"));
        }
        // A different executable or another user can still own the listener.
        drop(TcpListener::bind(bind)?);
        let mut tmp = NamedTempFile::new_in(root)?;
        writeln!(tmp, "{}", process::id())?;
        tmp.as_file().sync_all()?;
        tmp.persist(root.join(format!("{NAME}.pid")))?;
        File::open(root)?.sync_all()?;
        // SAFETY: the borrowed lock is valid throughout and only its
        // close-on-exec bit changes. The new relay inherits exclusivity.
        if unsafe { libc::fcntl(lock.as_raw_fd(), libc::F_SETFD, 0) } < 0 {
            return Err(Error::last_os_error());
        }
        let mut cmd = Command::new(format!("/proc/self/fd/{}", bin.as_raw_fd()));
        cmd.arg0(root.join(NAME))
            .args(["serve", "--helius", "--state-dir"])
            .arg(root.join("pool"))
            .arg("--relayer-keypair")
            .arg(key)
            .args(["--bind", bind]);
        Ok((bin, cmd))
    }

    pub fn run() -> io::Result<()> {
        let root = &env::current_dir()?;
        let args: Vec<_> = env::args().skip(1).collect();
        let check = args.first().is_some_and(|a| a == "--check");
        let (key, bind) = match &args[usize::from(check)..] {
            [k, key, b, bind] if k == "--relayer-keypair" && b == "--bind" => {
                (Path::new(key), bind)
            }
            _ => {
                return Err(refuse(
                    "usage: relay-guard [--check] --relayer-keypair PATH --bind IP:PORT",
                ))
            }
        };
        let pin = approved_pin(root)?;
        let bin = installed(root, &pin, key)?;
        let pid_file = root.join(format!("{NAME}.pid"));
        let previous = if pid_file.try_exists()? {
            Some(
                fs::read_to_string(pid_file)?
                    .trim()
                    .parse::<i32>()
                    .map_err(|_| refuse("invalid relay pid"))?,
            )
        } else {
            None
        };
        if check {
            println!("Matching relay PIDs {:?}", owners(&bin, previous)?);
            return Ok(());
        }
        if fs::metadata("/proc/self")?.uid() == 0 {
            return Err(refuse("use the deployment user"));
        }
        let lock = claim(root)?;
        loop {
            match owners(&bin, previous)?.as_slice() {
                [] => break,
                [pid] => wait_for_exit(*pid, &bin)?,
                _ => return Err(refuse("multiple relay owners")),
            }
            std::thread::sleep(Duration::from_secs(10));
        }
        let (_installed, mut cmd) = handoff(root, &pin, key, bind, &lock)?;
        Err(cmd.exec())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn fixture() -> (tempfile::TempDir, String) {
            let dir = tempfile::tempdir().unwrap();
            let exe = dir.path().join(NAME);
            fs::copy("/bin/sleep", &exe).unwrap();
            let pin = hex::encode(Sha256::digest(fs::read(exe).unwrap()));
            fs::write(
                dir.path().join("relay.sha256"),
                format!("{pin}  ./{NAME}\n"),
            )
            .unwrap();
            fs::create_dir(dir.path().join("pool")).unwrap();
            for name in ["pool/config.json", "pool/ledger.json", "relayer.json"] {
                fs::write(dir.path().join(name), b"dummy").unwrap();
            }
            (dir, pin)
        }

        #[test]
        fn incomplete_owner_list_blocks_handoff() {
            let inspect = |code| inspected::<()>(Err(Error::from_raw_os_error(code)), true);
            assert!(
                inspected::<()>(Err(Error::from_raw_os_error(libc::EACCES)), false)
                    .unwrap()
                    .is_none()
            );
            assert_eq!(inspect(libc::ENOENT).unwrap(), None);
            assert_eq!(inspect(libc::ESRCH).unwrap(), None);
            assert!(inspect(libc::EACCES).is_err());
            assert!(inspect(libc::EPERM).is_err());
        }

        #[test]
        fn waits_for_exit_of_live_owner() {
            let (dir, pin) = fixture();
            let bin = installed(dir.path(), &pin, &dir.path().join("relayer.json")).unwrap();
            // /bin/sleep may be a multicall binary dispatching by /proc/self/exe.
            let sleep = dir.path().join("sleep");
            fs::hard_link(dir.path().join(NAME), &sleep).unwrap();
            let mut old = Command::new(sleep).arg("1").spawn().unwrap();
            let pid = old.id() as i32;
            assert_eq!(owners(&bin, Some(pid)).unwrap(), [pid]);
            wait_for_exit(pid, &bin).unwrap();
            assert!(old.try_wait().unwrap().unwrap().success());
        }

        #[test]
        fn refuses_missing_state_and_changed_pin_at_handoff() {
            let (dir, pin) = fixture();
            let root = dir.path();
            let lock = claim(root).unwrap();
            let key = root.join("relayer.json");
            installed(root, &pin, &key).unwrap();
            fs::write(root.join(NAME), b"replacement").unwrap();
            assert_eq!(
                handoff(root, &pin, &key, "127.0.0.1:0", &lock)
                    .unwrap_err()
                    .kind(),
                ErrorKind::InvalidData
            );
            assert!(!root.join(format!("{NAME}.pid")).exists());
            fs::copy("/bin/sleep", root.join(NAME)).unwrap();
            fs::remove_file(root.join("pool/ledger.json")).unwrap();
            assert_eq!(
                installed(root, &pin, &key).unwrap_err().kind(),
                ErrorKind::InvalidData
            );
        }

        #[test]
        fn exclusive_handoff_requires_free_socket_and_pins_open_executable() {
            let (dir, pin) = fixture();
            let root = dir.path();
            let lock = claim(root).unwrap();
            assert_eq!(claim(root).unwrap_err().kind(), ErrorKind::WouldBlock);
            let busy = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = busy.local_addr().unwrap().to_string();
            let key = root.join("relayer.json");
            assert_eq!(
                handoff(root, &pin, &key, &addr, &lock).unwrap_err().kind(),
                ErrorKind::AddrInUse
            );
            assert!(!root.join(format!("{NAME}.pid")).exists());
            let (_bin, cmd) = handoff(root, &pin, &key, "127.0.0.1:0", &lock).unwrap();
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                [
                    "serve",
                    "--helius",
                    "--state-dir",
                    root.join("pool").to_str().unwrap(),
                    "--relayer-keypair",
                    key.to_str().unwrap(),
                    "--bind",
                    "127.0.0.1:0"
                ]
            );
            fs::rename(root.join(NAME), root.join("previous")).unwrap();
            fs::write(root.join(NAME), b"replacement").unwrap();
            assert_eq!(
                hex::encode(Sha256::digest(fs::read(cmd.get_program()).unwrap())),
                pin
            );
            assert_eq!(
                fs::read_to_string(root.join(format!("{NAME}.pid")))
                    .unwrap()
                    .trim(),
                process::id().to_string()
            );
            // SAFETY: query the flags on a live, borrowed descriptor.
            assert_eq!(unsafe { libc::fcntl(lock.as_raw_fd(), libc::F_GETFD) }, 0);
        }

        #[test]
        fn requires_unambiguous_current_operator_pin() {
            let (dir, pin) = fixture();
            let root = dir.path();
            let key = root.join("relayer.json");
            let lock = claim(root).unwrap();
            assert_eq!(approved_pin(root).unwrap(), pin);
            for invalid in [
                format!("{pin}  other"),
                format!("{pin}  {NAME}\n{pin} *{NAME}"),
                format!("bad  {NAME}"),
            ] {
                fs::write(root.join("relay.sha256"), invalid).unwrap();
                assert_eq!(
                    approved_pin(root).unwrap_err().kind(),
                    ErrorKind::InvalidData
                );
            }
            fs::write(
                root.join("relay.sha256"),
                format!("{}  {NAME}", "0".repeat(64)),
            )
            .unwrap();
            assert_eq!(
                handoff(root, &pin, &key, "127.0.0.1:0", &lock)
                    .unwrap_err()
                    .kind(),
                ErrorKind::InvalidData
            );
            assert!(!root.join(format!("{NAME}.pid")).exists());
        }
    }
}
