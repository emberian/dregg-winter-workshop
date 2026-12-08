//! `#tooth`: the `keygate` binary end to end. A real daemon process, the
//! real CLI, and a one-thread HTTP upstream.

use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::{Child, Command, Output, Stdio};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

const SECRET: &str = "ghp_cli_secret_0123456789";

/// Answers every request with a fixed body and records the request heads.
fn upstream() -> (String, Arc<Mutex<Vec<String>>>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let origin = format!("http://{}", listener.local_addr().unwrap());
    let heads = Arc::new(Mutex::new(Vec::new()));
    let seen = heads.clone();
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let Ok(mut stream) = stream else { return };
            let mut head = Vec::new();
            let mut byte = [0u8; 1];
            while !head.ends_with(b"\r\n\r\n") {
                match stream.read(&mut byte) {
                    Ok(1) => head.push(byte[0]),
                    _ => break,
                }
            }
            seen.lock()
                .unwrap()
                .push(String::from_utf8_lossy(&head).to_ascii_lowercase());
            let body = br#"{"full_name":"o/r"}"#;
            let _ = write!(stream, "HTTP/1.1 200 OK\r\ncontent-type: application/json\r\ncontent-length: {}\r\nconnection: close\r\n\r\n", body.len());
            let _ = stream.write_all(body);
        }
    });
    (origin, heads)
}

struct Daemon(Option<Child>);

impl Daemon {
    fn new(child: Child) -> Self {
        Daemon(Some(child))
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn id(&self) -> u32 {
        self.0.as_ref().expect("live child").id()
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fn try_wait(&mut self) -> std::io::Result<Option<std::process::ExitStatus>> {
        self.0.as_mut().expect("live child").try_wait()
    }

    fn into_output(mut self) -> Output {
        self.0
            .take()
            .expect("live child")
            .wait_with_output()
            .unwrap()
    }
}

impl Drop for Daemon {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

fn keygate(state: &Path) -> Command {
    let mut command = Command::new(env!("CARGO_BIN_EXE_keygate"));
    command
        .arg("--state")
        .arg(state)
        .env_remove("KEYGATE_TOKEN")
        .env_remove("KEYGATE_SOCKET");
    command
}

fn run(command: &mut Command, stdin: &str) -> Output {
    let mut child = Daemon::new(
        command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let mut input = child.0.as_mut().unwrap().stdin.take().unwrap();
    if let Err(e) = input.write_all(stdin.as_bytes()) {
        assert_eq!(
            e.kind(),
            std::io::ErrorKind::BrokenPipe,
            "unexpected stdin write error: {e}"
        );
    }
    drop(input);
    child.into_output()
}

fn ok(command: &mut Command, stdin: &str) -> String {
    let output = run(command, stdin);
    assert!(
        output.status.success(),
        "command failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap().trim().to_owned()
}

#[test]
fn tooth_cli_init_serve_set_mint_attenuate_forward_revoke() {
    let (origin, heads) = upstream();
    let dir = private_tempdir();
    let state = dir.path().join("state");

    assert!(ok(keygate(&state).arg("init"), "").contains("initialized"));
    assert!(
        !run(keygate(&state).arg("init"), "").status.success(),
        "init must not clobber an existing master key"
    );
    std::fs::write(
        state.join("keygate.toml"),
        format!("[broker]\ndeployment = \"development\"\n[services.gh]\norigin = \"{origin}\"\nbuffered_paths = [\"/repos\"]\n"),
    )
    .unwrap();

    let _daemon = Daemon::new(
        keygate(&state)
            .arg("serve")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let socket = state.join("keygate.sock");
    let deadline = Instant::now() + Duration::from_secs(20);
    while !socket.exists() {
        assert!(
            Instant::now() < deadline,
            "the broker never bound its socket"
        );
        std::thread::sleep(Duration::from_millis(20));
    }

    assert!(ok(keygate(&state).arg("ls"), "").contains("unset"));
    // The secret goes in on stdin, never argv.
    assert_eq!(
        ok(
            keygate(&state).args(["set", "service", "gh"]),
            &format!("{SECRET}\n")
        ),
        "ok"
    );
    assert!(ok(keygate(&state).arg("ls"), "").contains("active"));

    // Invalid UTF-8 in `--token-file` fails cleanly without echoing raw bytes.
    let bad_token_file = dir.path().join("bad-token.bin");
    std::fs::write(&bad_token_file, b"kgm_secret\xff\xfesuffix").unwrap();
    let bad_out = run(
        keygate(&state)
            .args(["forward", "service", "gh", "GET", "/repos"])
            .arg("--token-file")
            .arg(&bad_token_file),
        "",
    );
    assert!(!bad_out.status.success());
    let bad_err = String::from_utf8_lossy(&bad_out.stderr);
    assert!(bad_err.contains("not valid UTF-8"), "{bad_err}");
    assert!(!bad_err.contains("kgm_secret"), "{bad_err}");

    let root = ok(
        keygate(&state).args([
            "mint",
            "--seat",
            "ci",
            "--namespace",
            "service",
            "--ttl-s",
            "600",
        ]),
        "",
    );
    assert!(root.starts_with("kgm_"));
    // Attenuation is offline: point it at a state dir with no broker at all.
    let nowhere = dir.path().join("nowhere");
    let narrowed = ok(
        keygate(&nowhere).args([
            "attenuate",
            "--token-file",
            "-",
            "--path-prefixes",
            "/repos/o",
            "--methods",
            "GET",
        ]),
        &root,
    );
    assert!(narrowed.len() > root.len());
    let inspected = ok(
        keygate(&nowhere)
            .arg("inspect")
            .env("KEYGATE_TOKEN", &narrowed),
        "",
    );
    assert!(
        inspected.contains("\"seat\": \"ci\"")
            && inspected.contains("/repos/o")
            && inspected.contains("expires_at_unix_s")
    );

    // Offline attenuation with `--guardrail-policy` / `--guardrail-descriptor-pin` / `--guardrail-pk`.
    let policy_hex = "11".repeat(32);
    let pin_hex = "22".repeat(32);
    let pk_hex = "33".repeat(32);
    let guarded = ok(
        keygate(&nowhere).args([
            "attenuate",
            "--token-file",
            "-",
            "--guardrail-policy",
            &policy_hex,
            "--guardrail-descriptor-pin",
            &pin_hex,
            "--guardrail-pk",
            &pk_hex,
        ]),
        &narrowed,
    );
    let guarded_inspected = ok(
        keygate(&nowhere)
            .arg("inspect")
            .env("KEYGATE_TOKEN", &guarded),
        "",
    );
    assert!(
        guarded_inspected.contains("\"guardrail_policy\"")
            && guarded_inspected.contains(&policy_hex)
            && guarded_inspected.contains(&pin_hex)
            && guarded_inspected.contains(&pk_hex),
        "{guarded_inspected}"
    );
    // Partial guardrail flags are refused by CLI parsing.
    assert!(!run(
        keygate(&nowhere).args([
            "attenuate",
            "--token-file",
            "-",
            "--guardrail-policy",
            &policy_hex,
        ]),
        &narrowed,
    )
    .status
    .success());

    let forward = |token: &str, path: &str| {
        run(
            keygate(&state)
                .args(["forward", "service", "gh", "GET", path])
                .env("KEYGATE_TOKEN", token),
            "",
        )
    };
    let reply = forward(&narrowed, "/repos/o/r");
    assert!(
        reply.status.success(),
        "{}",
        String::from_utf8_lossy(&reply.stderr)
    );
    assert_eq!(reply.stdout, br#"{"full_name":"o/r"}"#);
    assert!(String::from_utf8_lossy(&reply.stderr).contains("status=200"));
    {
        let heads = heads.lock().unwrap();
        assert_eq!(heads.len(), 1);
        assert!(heads[0].starts_with("get /repos/o/r http/1.1"));
        assert!(
            heads[0].contains(&format!("authorization: bearer {SECRET}")),
            "the upstream gets the sealed secret"
        );
        assert!(!heads[0].contains("kgm_"), "the macaroon stays home");
    }

    // The narrowed token is refused outside its prefix; the root is not.
    let outside = forward(&narrowed, "/repos/other/r");
    assert!(!outside.status.success());
    assert!(String::from_utf8_lossy(&outside.stderr).contains("denied"));
    assert!(forward(&root, "/repos/other/r").status.success());
    let dotdot = forward(&root, "/repos/o/../../admin");
    assert!(String::from_utf8_lossy(&dotdot.stderr).contains("path_refused"));

    let revoked = ok(keygate(&state).args(["revoke", "service", "gh"]), "");
    assert_eq!(revoked.lines().next(), Some("revoked"));
    assert!(
        revoked.contains("keygate forget"),
        "revoke says the old secret is still guarded"
    );
    let after = forward(&root, "/repos/o/again");
    assert!(!after.status.success());
    assert!(String::from_utf8_lossy(&after.stderr).contains("revoked"));
    assert_eq!(heads.lock().unwrap().len(), 2);

    // Nothing on disk holds the secret in the clear.
    for dir in [state.clone(), state.join("services")] {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_file() {
                let bytes = std::fs::read(&path).unwrap();
                assert!(
                    !bytes.windows(SECRET.len()).any(|w| w == SECRET.as_bytes()),
                    "{} holds the plaintext secret",
                    path.display()
                );
            }
        }
    }
}

/// A temp directory nobody else can write. `tempfile` honours the umask,
/// and a group-writable directory above the state directory is (rightly)
/// refused by the broker's custody check.
fn private_tempdir() -> tempfile::TempDir {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o755)).unwrap();
    dir
}

const DEV: &str = "[broker]\ndeployment = \"development\"\n";

/// Initialize `state`, install `config` (keeping the 0600 mode `init`
/// gave the file), and start the broker.
fn start(state: &Path, config: Option<&str>) -> Daemon {
    assert!(ok(keygate(state).arg("init"), "").contains("initialized"));
    if let Some(config) = config {
        std::fs::write(state.join("keygate.toml"), config).unwrap();
    }
    let daemon = Daemon::new(
        keygate(state)
            .arg("serve")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let socket = state.join("keygate.sock");
    let deadline = Instant::now() + Duration::from_secs(20);
    while !socket.exists() {
        assert!(
            Instant::now() < deadline,
            "the broker never bound its socket"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    daemon
}

/// Run a command that is expected to exit on its own. If it is still
/// running after ten seconds (a broker that started when it should have
/// refused), it is killed and reported as having succeeded.
#[cfg(any(target_os = "linux", target_os = "macos"))]
fn exits(command: &mut Command) -> Output {
    let mut child = Daemon::new(
        command
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap(),
    );
    let deadline = Instant::now() + Duration::from_secs(10);
    while child.try_wait().unwrap().is_none() {
        if Instant::now() > deadline {
            drop(child);
            return Command::new("true").output().unwrap();
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    child.into_output()
}

fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// #tooth (audit 3, 19): the serving process cannot be read by its own
/// uid, and it does not start on a config or state directory that others
/// could have written.
#[cfg(target_os = "linux")]
#[test]
fn tooth_serve_hardens_the_process_and_checks_custody() {
    use std::os::unix::fs::PermissionsExt;
    let (origin, _heads) = upstream();
    let dir = private_tempdir();
    let state = dir.path().join("state");
    let config =
        format!("{DEV}[services.gh]\norigin = \"{origin}\"\nbuffered_paths = [\"/repos\"]\n");
    let daemon = start(&state, Some(&config));
    let pid = daemon.id();

    // Control: an ordinary process of ours is readable through /proc.
    let plain = Daemon::new(Command::new("sleep").arg("30").spawn().unwrap());
    assert!(std::fs::read(format!("/proc/{}/environ", plain.id())).is_ok());
    assert!(std::fs::File::open(format!("/proc/{}/mem", plain.id())).is_ok());
    drop(plain);

    // The broker is not: PR_SET_DUMPABLE=0 hands its /proc entries to root,
    // which also means no ptrace attach and no core file from this uid.
    for file in ["mem", "environ", "maps"] {
        let err = std::fs::File::open(format!("/proc/{pid}/{file}")).err();
        assert_eq!(
            err.map(|e| e.kind()),
            Some(std::io::ErrorKind::PermissionDenied),
            "/proc/{pid}/{file} is readable by the broker's own uid"
        );
    }
    let limits = std::fs::read_to_string(format!("/proc/{pid}/limits")).unwrap();
    let core = limits
        .lines()
        .find(|l| l.starts_with("Max core file size"))
        .unwrap();
    assert_eq!(
        core.split_whitespace().skip(4).take(2).collect::<Vec<_>>(),
        ["0", "0"],
        "{core}"
    );
    // It still works, and both duplicate `serve` and `init` refuse while
    // the running daemon holds the state lock.
    let dup_serve = exits(keygate(&state).arg("serve"));
    assert!(!dup_serve.status.success());
    assert!(
        stderr(&dup_serve).contains("already owned by a running broker"),
        "{}",
        stderr(&dup_serve)
    );
    let dup_init = exits(keygate(&state).arg("init"));
    assert!(!dup_init.status.success());
    assert!(
        stderr(&dup_init).contains("already owned by a running broker"),
        "{}",
        stderr(&dup_init)
    );
    assert!(ok(keygate(&state).arg("ls"), "").contains("unset"));
    drop(daemon);

    // Custody: each of these refuses to start, and says why.
    let config_path = state.join("keygate.toml");
    let refuses = |why: &str| {
        let output = exits(keygate(&state).arg("serve"));
        assert!(!output.status.success(), "served despite: {why}");
        assert!(stderr(&output).contains(why), "{}", stderr(&output));
    };
    for writable in [0o660, 0o606, 0o666] {
        std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(writable)).unwrap();
        refuses("writable");
    }
    std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(0o600)).unwrap();
    let real = state.join("real.toml");
    std::fs::rename(&config_path, &real).unwrap();
    std::os::unix::fs::symlink(&real, &config_path).unwrap();
    assert!(
        !exits(keygate(&state).arg("serve")).status.success(),
        "served a symlinked config"
    );
    std::fs::remove_file(&config_path).unwrap();
    std::fs::rename(&real, &config_path).unwrap();
    for loose in [0o750, 0o755] {
        std::fs::set_permissions(&state, std::fs::Permissions::from_mode(loose)).unwrap();
        refuses("must be 0700");
    }
    std::fs::set_permissions(&state, std::fs::Permissions::from_mode(0o700)).unwrap();
    // A separated deployment over plain-http loopback, or with no operator
    // list, is a config error.
    std::fs::write(&config_path, config.replace("development", "separated")).unwrap();
    refuses("operator_uids is empty");
    std::fs::write(
        &config_path,
        config.replace("deployment = \"development\"", "operator_uids = [1]"),
    )
    .unwrap();
    refuses("development transport");
}

/// #tooth (audit 3, 19): on macOS the serving process marks itself
/// `PT_DENY_ATTACH` (`P_LNOATTACH` in XNU), rejecting same-uid `ptrace`
/// attachment with `EBUSY` + `SIGSEGV` while an unhardened control child does
/// not, and refuses to start on untrusted config or state custody.
#[cfg(target_os = "macos")]
#[test]
fn tooth_serve_hardens_the_process_and_checks_custody() {
    use std::os::unix::fs::PermissionsExt;

    const PROBE_ENV: &str = "KEYGATE_TEST_PT_PROBE_PID";
    if let Ok(pid_str) = std::env::var(PROBE_ENV) {
        use std::sync::atomic::{AtomicI32, Ordering};

        static SEGV_PIPE_WR: AtomicI32 = AtomicI32::new(-1);
        extern "C" fn on_segv(_: libc::c_int) {
            let fd = SEGV_PIPE_WR.load(Ordering::Relaxed);
            if fd >= 0 {
                let byte = b'S';
                // SAFETY: `write(2)` to a valid pipe fd is async-signal-safe.
                #[allow(unsafe_code)]
                unsafe {
                    let _ = libc::write(fd, (&raw const byte).cast(), 1);
                }
            }
        }
        let pid: libc::pid_t = pid_str.parse().unwrap();
        // SAFETY: installs an async-signal-safe `SIGSEGV` handler writing one
        // byte to a self-pipe, probes `PT_ATTACHEXC` against `pid`, and detaches
        // if attachment succeeded. On XNU, a target with `P_LNOATTACH` causes
        // the kernel to return `-1` / `EBUSY` and deliver process-directed
        // `SIGSEGV` (which may run on the main thread while `libtest` runs this
        // test on a worker thread, so `poll` waits on the self-pipe).
        #[allow(unsafe_code)]
        let (rc, err, got_segv) = unsafe {
            let mut fds = [-1i32; 2];
            assert_eq!(libc::pipe(fds.as_mut_ptr()), 0);
            SEGV_PIPE_WR.store(fds[1], Ordering::Release);
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = on_segv as *const () as usize;
            assert_eq!(
                libc::sigaction(libc::SIGSEGV, &action, std::ptr::null_mut()),
                0
            );
            let rc = libc::ptrace(libc::PT_ATTACHEXC, pid, std::ptr::null_mut(), 0);
            let err = std::io::Error::last_os_error().raw_os_error();
            if rc == 0 {
                let mut status: libc::c_int = 0;
                libc::waitpid(pid, &mut status, libc::WUNTRACED);
                libc::ptrace(libc::PT_DETACH, pid, std::ptr::dangling_mut(), 0);
            }
            let got_segv = if rc == -1 && err == Some(libc::EBUSY) {
                let mut pfd = libc::pollfd {
                    fd: fds[0],
                    events: libc::POLLIN,
                    revents: 0,
                };
                let ready = libc::poll(&mut pfd, 1, 500);
                ready > 0 && (pfd.revents & libc::POLLIN) != 0
            } else {
                false
            };
            SEGV_PIPE_WR.store(-1, Ordering::Release);
            libc::close(fds[0]);
            libc::close(fds[1]);
            (rc, err, got_segv)
        };
        if rc == -1 && err == Some(libc::EBUSY) && got_segv {
            println!("KEYGATE_PT_PROBE=deny_attach");
        } else {
            println!("KEYGATE_PT_PROBE=normal rc={rc} errno={err:?} segv={got_segv}");
        }
        return;
    }

    let probe_deny_attach = |pid: u32| -> bool {
        let output = Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "tooth_serve_hardens_the_process_and_checks_custody",
                "--test-threads=1",
                "--nocapture",
            ])
            .env(PROBE_ENV, pid.to_string())
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "ptrace probe failed:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            stderr(&output)
        );
        let stdout = String::from_utf8_lossy(&output.stdout);
        if stdout.contains("KEYGATE_PT_PROBE=deny_attach") {
            true
        } else if stdout.contains("KEYGATE_PT_PROBE=normal") {
            false
        } else {
            panic!("unexpected probe output: {stdout}");
        }
    };

    let (origin, _heads) = upstream();
    let dir = private_tempdir();
    let state = dir.path().join("state");
    let config =
        format!("{DEV}[services.gh]\norigin = \"{origin}\"\nbuffered_paths = [\"/repos\"]\n");
    let mut daemon = start(&state, Some(&config));
    let pid = daemon.id();

    // Control: an ordinary process does not have `P_LNOATTACH` set.
    let plain = Daemon::new(Command::new("sleep").arg("30").spawn().unwrap());
    assert!(
        !probe_deny_attach(plain.id()),
        "plain sleep unexpectedly tripped P_LNOATTACH"
    );
    drop(plain);

    // The broker called `PT_DENY_ATTACH`, so XNU enforces `P_LNOATTACH`.
    assert!(
        probe_deny_attach(pid),
        "broker pid {pid} did not enforce PT_DENY_ATTACH"
    );
    assert!(
        daemon.try_wait().unwrap().is_none(),
        "broker died during attach probe"
    );

    // It still works, and both duplicate `serve` and `init` refuse while
    // the running daemon holds the state lock.
    let dup_serve = exits(keygate(&state).arg("serve"));
    assert!(!dup_serve.status.success());
    assert!(
        stderr(&dup_serve).contains("already owned by a running broker"),
        "{}",
        stderr(&dup_serve)
    );
    let dup_init = exits(keygate(&state).arg("init"));
    assert!(!dup_init.status.success());
    assert!(
        stderr(&dup_init).contains("already owned by a running broker"),
        "{}",
        stderr(&dup_init)
    );
    assert!(ok(keygate(&state).arg("ls"), "").contains("unset"));
    drop(daemon);

    // Custody: each of these refuses to start, and says why.
    let config_path = state.join("keygate.toml");
    let refuses = |why: &str| {
        let output = exits(keygate(&state).arg("serve"));
        assert!(!output.status.success(), "served despite: {why}");
        assert!(stderr(&output).contains(why), "{}", stderr(&output));
    };
    for writable in [0o660, 0o606, 0o666] {
        std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(writable)).unwrap();
        refuses("writable");
    }
    std::fs::set_permissions(&config_path, std::fs::Permissions::from_mode(0o600)).unwrap();
    let real = state.join("real.toml");
    std::fs::rename(&config_path, &real).unwrap();
    std::os::unix::fs::symlink(&real, &config_path).unwrap();
    assert!(
        !exits(keygate(&state).arg("serve")).status.success(),
        "served a symlinked config"
    );
    std::fs::remove_file(&config_path).unwrap();
    std::fs::rename(&real, &config_path).unwrap();
    for loose in [0o750, 0o755] {
        std::fs::set_permissions(&state, std::fs::Permissions::from_mode(loose)).unwrap();
        refuses("must be 0700");
    }
    std::fs::set_permissions(&state, std::fs::Permissions::from_mode(0o700)).unwrap();
    // A separated deployment over plain-http loopback, or with no operator
    // list, is a config error.
    std::fs::write(&config_path, config.replace("development", "separated")).unwrap();
    refuses("operator_uids is empty");
    std::fs::write(
        &config_path,
        config.replace("deployment = \"development\"", "operator_uids = [1]"),
    )
    .unwrap();
    refuses("development transport");
}

/// #tooth (audit 3): what `keygate init` writes is a separated deployment,
/// and it boots as one: the initializing uid operates it and is not served
/// as a caller.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[test]
fn tooth_default_init_boots_separated() {
    let dir = private_tempdir();
    let state = dir.path().join("state");
    let _daemon = start(&state, None);

    let hello = ok(keygate(&state).arg("hello"), "");
    for expected in [
        "\"deployment\": \"separated\"",
        "\"operator\": true",
        "\"caller\": false",
    ] {
        assert!(hello.contains(expected), "{hello}");
    }
    let status = ok(keygate(&state).arg("status"), "");
    assert!(status.contains("\"deployment\": \"separated\""), "{status}");

    // Operating works; calling, from the broker's own uid, does not.
    assert_eq!(
        ok(
            keygate(&state).args(["set", "service", "github"]),
            "ghp_separated_secret_0001\n"
        ),
        "ok"
    );
    let token = ok(keygate(&state).args(["mint", "--seat", "ci"]), "");
    let refused = run(
        keygate(&state)
            .args(["forward", "service", "github", "GET", "/repos/o/r"])
            .env("KEYGATE_TOKEN", &token),
        "",
    );
    assert!(!refused.status.success());
    assert!(stderr(&refused).contains("own uid"), "{}", stderr(&refused));
}

/// Separated mode requires process memory protection implemented on Linux and macOS.
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
#[test]
fn separated_startup_refuses_missing_memory_protection() {
    let dir = private_tempdir();
    let state = dir.path().join("state");
    ok(keygate(&state).arg("init"), "");
    let refused = run(keygate(&state).arg("serve"), "");
    assert!(!refused.status.success());
    assert!(
        stderr(&refused).contains("cannot make this process's memory private"),
        "{}",
        stderr(&refused)
    );
    assert!(!state.join("keygate.sock").exists());
}

/// #tooth (audit 5, 19): rotation retires, `forget` drops, and the CLI
/// will not hand a secret to a listener that is not the expected broker.
#[test]
fn tooth_cli_retire_forget_and_broker_identity() {
    let (origin, _heads) = upstream();
    let dir = private_tempdir();
    let state = dir.path().join("state");
    let config =
        format!("{DEV}[services.gh]\norigin = \"{origin}\"\nbuffered_paths = [\"/repos\"]\n");
    let _daemon = start(&state, Some(&config));
    let ls = || ok(keygate(&state).arg("ls"), "");
    let set = |secret: &str, extra: &[&str]| {
        run(
            keygate(&state).args(["set", "service", "gh"]).args(extra),
            secret,
        )
    };

    assert!(set("ghp_first_secret_000001\n", &[]).status.success());
    assert!(set("ghp_second_secret_00002\n", &[]).status.success());
    assert!(
        ls().contains("gen=2") && ls().contains("retired=1"),
        "{}",
        ls()
    );
    assert_eq!(
        ok(keygate(&state).args(["forget", "service", "gh"]), ""),
        "forgotten"
    );
    assert!(ls().contains("retired=0"), "{}", ls());
    assert!(set("ghp_third_secret_000003\n", &["--forget-retired"])
        .status
        .success());
    assert!(
        ls().contains("gen=3") && ls().contains("retired=0"),
        "{}",
        ls()
    );
    assert!(ok(
        keygate(&state).args(["revoke", "service", "gh", "--forget"]),
        ""
    )
    .starts_with("revoked"));
    assert!(
        ls().contains("revoked") && ls().contains("retired=0"),
        "{}",
        ls()
    );

    // The wrong broker uid: refused before the secret is written to it.
    let wrong = set(
        "ghp_never_sent_secret_04\n",
        &["--broker-uid", "4294967294"],
    );
    assert!(!wrong.status.success());
    assert!(
        stderr(&wrong).contains("not the expected uid"),
        "{}",
        stderr(&wrong)
    );
    assert!(
        ls().contains("gen=3"),
        "nothing reached the broker: {}",
        ls()
    );
    // A directory others can write does not vouch for the socket in it.
    use std::os::unix::fs::PermissionsExt;
    let moved = dir.path().join("shared");
    std::fs::create_dir(&moved).unwrap();
    std::fs::set_permissions(&moved, std::fs::Permissions::from_mode(0o777)).unwrap();
    let link = moved.join("keygate.sock");
    std::fs::hard_link(state.join("keygate.sock"), &link).unwrap();
    let via_shared = run(keygate(&state).arg("--socket").arg(&link).arg("ls"), "");
    assert!(!via_shared.status.success());
    assert!(
        stderr(&via_shared).contains("could have replaced"),
        "{}",
        stderr(&via_shared)
    );
}

/// #tooth (audit 3): the separated deployment between genuinely different
/// kernel uids. The script enters a private user namespace with a range of
/// subordinate uids, runs the broker as one uid and callers as two others,
/// and checks peer credentials, custody and the own-uid rule for real. No
/// host root and no host accounts are involved; where the host cannot map
/// subordinate uids the test says it was skipped.
#[cfg(target_os = "linux")]
#[test]
fn tooth_real_multi_uid_separation() {
    let script = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../scripts/multiuid-acceptance.sh");
    let output = Command::new("bash")
        .arg(&script)
        .arg(env!("CARGO_BIN_EXE_keygate"))
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    if output.status.code() == Some(77) {
        eprintln!("{}", stdout.trim());
        return;
    }
    assert!(
        output.status.success() && stdout.contains("multiuid: all checks passed"),
        "multi-uid acceptance failed:\n{stdout}\n{}",
        stderr(&output)
    );
    for line in stdout
        .lines()
        .filter(|l| l.starts_with("PASS") || l.starts_with("NOTE"))
    {
        println!("{line}");
    }
    assert!(stdout.matches("PASS:").count() >= 5, "{stdout}");
}

/// An owner signs a `DRGTAB01` tab policy offline, the operator installs
/// it in a running daemon, and the agent gets a `108 B` `DTIK0001` PayWord tick
/// frame without ever being handed `pay_seed`; a rollback is refused.
#[test]
fn cli_channel_agent_releases_ticks_without_pay_seed_and_cannot_replay() {
    let (origin, _heads) = upstream();
    let dir = private_tempdir();
    let state = dir.path().join("state");
    ok(keygate(&state).arg("init"), "");
    let owner_seed = "31".repeat(32);
    let owner_pubkey = hex::encode(
        ring::signature::KeyPair::public_key(
            &ring::signature::Ed25519KeyPair::from_seed_unchecked(&[0x31; 32]).unwrap(),
        )
        .as_ref(),
    );
    std::fs::write(
        state.join("keygate.toml"),
        format!("[broker]\ndeployment = \"development\"\nchannel_owner_pubkeys = [\"{owner_pubkey}\"]\n[services.gh]\norigin = \"{origin}\"\nbuffered_paths = [\"/repos\"]\n"),
    )
    .unwrap();
    let _daemon = Daemon::new(
        keygate(&state)
            .arg("serve")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .spawn()
            .unwrap(),
    );
    let socket = state.join("keygate.sock");
    let deadline = Instant::now() + Duration::from_secs(20);
    while !socket.exists() {
        assert!(
            Instant::now() < deadline,
            "the broker never bound its socket"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
    let uid = std::os::unix::fs::MetadataExt::uid(&std::fs::metadata(&state).unwrap()).to_string();
    let channel = "c4".repeat(32);
    let allowance = "a4".repeat(32);
    let chain_id = "b4".repeat(32);
    let key_id = "1d".repeat(32);
    let settle_dom = ok(
        keygate(&state).args([
            "channel",
            "settle-dom",
            "--program-id",
            &"70".repeat(32),
            "--genesis-hash",
            &"9e".repeat(32),
        ]),
        "",
    )
    .trim()
    .to_owned();
    assert_eq!(settle_dom.len(), 64);
    let json = |text: String| -> serde_json::Value { serde_json::from_str(&text).unwrap() };

    let key = json(ok(
        keygate(&state).args(["channel", "key", "--key-id", &key_id]),
        "",
    ));
    let pubkey = key["pubkey"].as_str().unwrap().to_owned();
    let pr = json(ok(
        keygate(&state).args([
            "channel",
            "pay-root",
            "--key-id",
            &key_id,
            "--tab-id",
            &channel,
            "--chain-id",
            &chain_id,
            "--settle-dom",
            &settle_dom,
            "--max-ticks",
            "1000",
        ]),
        "",
    ));
    let pay_root = pr["pay_root"].as_str().unwrap().to_owned();
    let signed_policy = ok(
        keygate(&state).args([
            "channel",
            "sign-policy",
            "--channel-id",
            &channel,
            "--allowance-id",
            &allowance,
            "--chain-id",
            &chain_id,
            "--settle-dom",
            &settle_dom,
            "--pay-root",
            &pay_root,
            "--key-id",
            &key_id,
            "--broker-pubkey",
            &pubkey,
            "--policy-version",
            "1",
            "--expiry-epoch",
            "18446744073709551615",
            "--max-ticks",
            "1000",
            "--unit-price",
            "1",
            "--deposit-cap",
            "1000",
            "--max-fee-per-prompt",
            "10",
            "--window-secs",
            "60",
            "--window-fee-cap",
            "100",
            "--agent-uid",
            &uid,
        ]),
        &owner_seed,
    );
    assert_eq!(
        json(ok(
            keygate(&state).args(["channel", "set-policy", "--policy-file", "-"]),
            &signed_policy,
        ))["type"],
        "ok"
    );
    let release = [
        "channel",
        "release-tick",
        "--tab-id",
        &channel,
        "--tick",
        "7",
        "--delta-ticks",
        "7",
        "--cum-fee",
        "7",
        "--delta-fee",
        "7",
    ];
    let unsettled = run(keygate(&state).args(release), "");
    assert!(!unsettled.status.success());
    assert!(String::from_utf8_lossy(&unsettled.stderr).contains("not settled"));
    let released = json(ok(
        keygate(&state).args(release).arg("--settled-freivalds-ok"),
        "",
    ));
    assert_eq!(released["pay_root"], pay_root.as_str());
    assert_eq!(released["tick"], 7);
    assert!(!released["frame_wire"].as_str().unwrap().is_empty());
    let replay = run(keygate(&state).args(release).arg("--settled-freivalds-ok"), "");
    assert!(!replay.status.success());
    assert!(String::from_utf8_lossy(&replay.stderr).contains("tick must advance"));
    let status = json(ok(
        keygate(&state).args(["channel", "status", "--channel-id", &channel]),
        "",
    ));
    assert_eq!(status["last_tick"], 7);
    assert_eq!(status["last_cum_fee"], 7);
    assert_eq!(status["settle_dom"], settle_dom.as_str());
    assert_eq!(status["expiry_epoch"], u64::MAX);
}
