use std::fs::File;
use std::process::{Command, Stdio};
// Construct the worker namespace in the trusted launcher before exec.
// In particular, never bind the buyer's job directory. Bubblewrap closes
// unrelated inherited descriptors. No network or host PID namespace.
pub fn isolated_worker(model: &str, mode: &str) -> std::process::Child {
    let mut cmd = Command::new("bwrap");
    cmd.args([
        "--unshare-all",
        "--new-session",
        "--die-with-parent",
        "--clearenv",
        "--ro-bind",
        "/lib",
        "/lib",
        "--ro-bind-try",
        "/lib64",
        "/lib64",
        "--proc",
        "/proc",
        "--ro-bind",
    ])
    .arg(std::env::current_exe().unwrap())
    .args(["/epoch", "--ro-bind"])
    .arg(std::fs::canonicalize(model).unwrap())
    .args(["/model", "--ro-bind"])
    .arg(std::fs::canonicalize("index").unwrap())
    .args([
        "/index",
        "--chdir",
        "/",
        "--remount-ro",
        "/",
        "/epoch",
        "/model",
        mode,
    ]);
    if mode == "probe" {
        cmd.arg(std::env::current_dir().unwrap());
    }
    cmd.stderr(Stdio::null())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .expect("launch isolated epoch worker")
}

// Only the local preflight probe learns the host job path. No serving
// worker inherits the buyer log or has the host directory in its argv.
pub fn preflight(args: &[String]) -> bool {
    if args.get(2).is_some_and(|s| s == "probe") {
        let host = std::path::Path::new(&args[3]);
        assert!(host.is_absolute());
        for name in (0..256)
            .map(|i| format!("layer-{i}"))
            .chain(["private-0".into(), "private-1".into()])
        {
            let denied = File::open(host.join(name)).unwrap_err().kind();
            assert!(matches!(
                denied,
                std::io::ErrorKind::NotFound | std::io::ErrorKind::PermissionDenied
            ));
        }
        File::open("index").unwrap();
        File::open(&args[1]).unwrap();
        return true;
    }
    if args.get(2).is_some_and(|s| s == "worker") {
        return false;
    }
    assert!(isolated_worker(&args[1], "probe").wait().unwrap().success());
    eprintln!("worker namespace denied 258 private paths");
    args.get(2).is_some_and(|s| s == "test-namespace")
}
