/*
 * SPDX-License-Identifier: AGPL-3.0-or-later
 */
//! Bring one stack up from one network description.
//!
//! ```text
//! fi-stack up NETWORK.json NEW_RUN_DIR
//! fi-stack check NETWORK.json [RUN_DIR]
//! fi-stack deploy NETWORK.json RUN_DIR [PHASE]
//! ```
//!
//! `deploy` runs the description's `deploy.steps` of PHASE (default
//! `deploy`) in the order written: each step is one child with the same
//! resolution, environment and working directory as a stack process, its
//! output in `RUN_DIR/logs/NAME.log`. A step must exit 0 and, if it names
//! a `creates` file, leave it non-empty; the first that does not ends the
//! run. `RUN_DIR/deploy-PHASE.json` records each step's command, exit
//! status and the SHA-256 of its `creates` file. A phase runs once per run
//! directory; a later phase (an owner signs in between) continues in the
//! same directory. Steps are not retried or resumed: a failed deployment
//! is run again into a new directory.
//!
//! `up` creates NEW_RUN_DIR (mode 0700), then starts every entry of
//! `stack.processes` as its own child, each after the entries it names in
//! `after` have written their `ready_file`. A child's output goes to
//! `RUN_DIR/logs/NAME.log`. Each start prints `started NAME pid PID log
//! FILE`. Once every `ready_file` exists and is not empty, `up` writes
//! `RUN_DIR/stack.json` (name, pid, executable, resolved arguments, ready
//! file and log of each process), prints `ready NAME FILE` for each role
//! and `up NETWORK stack RUN_DIR/stack.json`, and stays in the foreground.
//! SIGINT or SIGTERM stops the children and exits 0. When a child exits by
//! itself, `up` stops the others and exits with 1 if that child failed and
//! 0 if it finished. A child that does not become ready within
//! `FI_STACK_READY_SECS` (default 600) counts as failed.
//!
//! `check` validates the description, resolves every variable in every
//! section and prints the start order with resolved commands. It starts
//! nothing. Without RUN_DIR it shows `${RUN}` as `/<RUN_DIR>`.
//!
//! # Schema
//!
//! ```json
//! { "schema": "dreggfi-network/1", "network": "local",
//!   "market": { "model": { "synthetic": { "seed": 1 } } },
//!   "stack": { "processes": [
//!     { "name": "funding-peer", "exe": "${BIN}/market-node",
//!       "args": ["funding-peer", "127.0.0.1:0", "${RUN}/observer"],
//!       "env": { "DREGG_MARKET_ROOT": "${RUN}/ledger" },
//!       "after": [], "ready_file": "${RUN}/observer/provider" } ] } }
//! ```
//!
//! `exe` and `ready_file` are absolute after resolution. `args` are passed
//! as written: there is no shell and no word splitting. `env` is added to
//! the environment `fi-stack` itself runs in. Every child also receives
//! `DREGG_NETWORK` (the absolute path of the description) and `FI_RUN` (the
//! run directory), and starts in the run directory. Strings may contain
//! `${RUN}`, `${BIN}` (the directory of this executable) and `${NAME}` (an
//! environment variable); a variable with no value is an error. The reader
//! is `dreggference_node::network`.
//!
//! # Relation to the deployed units
//!
//! On the deployed hosts each role is one systemd unit in
//! `dreggference/web/ops/*.service`: one `ExecStart` per role, `After=` for
//! order, `Environment=` for its settings and `KillMode=control-group` to
//! stop it. A `stack.processes` entry carries the same four things for one
//! role on one machine, so a role's command line is written once and a
//! unit can run the same line. `fi-stack` does not restart a role, limit
//! its memory or drop privileges. The units do that with `Restart=`,
//! `MemoryMax=` and `NoNewPrivileges=`. It is the foreground supervisor for
//! a development machine and for cargo tests.
//!
//! Children stay in the process group of `fi-stack`, so a caller that
//! started `fi-stack` as a group leader can also stop the whole stack by
//! that one group. `fi-stack` itself only signals the process IDs it holds.

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();
#[cfg(unix)]
mod stack {
    use dreggference_node::network::{Description, Process};
    use std::{
        fs,
        os::unix::fs::DirBuilderExt,
        path::{Path, PathBuf},
        process::{Child, Command, ExitStatus, Stdio},
        sync::atomic::{AtomicBool, Ordering},
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, String>;
    static STOP: AtomicBool = AtomicBool::new(false);
    const POLL: Duration = Duration::from_millis(50);

    extern "C" fn request_stop(_: libc::c_int) {
        STOP.store(true, Ordering::SeqCst);
    }

    struct Running {
        process: Process,
        child: Child,
        log: PathBuf,
    }

    enum Ended {
        Requested,
        Child(String, ExitStatus),
        NotReady(String),
    }

    fn text(e: impl std::fmt::Display) -> String {
        e.to_string()
    }

    fn ready(file: &Path) -> bool {
        fs::metadata(file).is_ok_and(|m| m.is_file() && m.len() > 0)
    }

    fn exited(running: &mut [Running]) -> Result<Option<Ended>> {
        for r in running {
            if let Some(status) = r.child.try_wait().map_err(text)? {
                // A terminal's interrupt reaches the whole process group.
                // Give this process's own handler a moment to record it.
                std::thread::sleep(POLL);
                if STOP.load(Ordering::SeqCst) {
                    return Ok(Some(Ended::Requested));
                }
                return Ok(Some(Ended::Child(r.process.name.clone(), status)));
            }
        }
        Ok(None)
    }

    /// Wait until `file` is ready. Returns early when a stop was requested,
    /// a child exited or the deadline passed.
    fn wait_ready(
        name: &str,
        file: &Path,
        running: &mut [Running],
        deadline: Instant,
    ) -> Result<Option<Ended>> {
        loop {
            if STOP.load(Ordering::SeqCst) {
                return Ok(Some(Ended::Requested));
            }
            if let Some(ended) = exited(running)? {
                return Ok(Some(ended));
            }
            if ready(file) {
                return Ok(None);
            }
            if Instant::now() >= deadline {
                return Ok(Some(Ended::NotReady(name.to_owned())));
            }
            std::thread::sleep(POLL);
        }
    }

    fn start(p: &Process, description: &Description, run: &Path) -> Result<Running> {
        let log = run.join("logs").join(format!("{}.log", p.name));
        let out = fs::File::create(&log).map_err(|e| format!("{}: {e}", log.display()))?;
        let err = out.try_clone().map_err(text)?;
        let child = Command::new(&p.exe)
            .args(&p.args)
            .envs(&p.env)
            .env(dreggference_node::network::ENV, description.path())
            .env(dreggference_node::network::RUN_ENV, run)
            .current_dir(run)
            .stdin(Stdio::null())
            .stdout(out)
            .stderr(err)
            .spawn()
            .map_err(|e| format!("start {} ({}): {e}", p.name, p.exe.display()))?;
        println!(
            "started {} pid {} log {}",
            p.name,
            child.id(),
            log.display()
        );
        Ok(Running {
            process: p.clone(),
            child,
            log,
        })
    }

    /// Ask every held child to stop, wait, and end the ones that remain.
    fn stop(running: &mut [Running]) {
        for r in running.iter_mut().rev() {
            if matches!(r.child.try_wait(), Ok(None)) {
                // SAFETY: the pid is a live child of this process that has
                // not been waited for, so it cannot name another process.
                unsafe { libc::kill(r.child.id() as libc::pid_t, libc::SIGTERM) };
            }
        }
        let deadline = Instant::now() + Duration::from_secs(10);
        for r in running.iter_mut().rev() {
            loop {
                match r.child.try_wait() {
                    Ok(None) if Instant::now() < deadline => std::thread::sleep(POLL),
                    Ok(None) => {
                        let _ = r.child.kill();
                        let _ = r.child.wait();
                        break;
                    }
                    _ => break,
                }
            }
            println!("stopped {}", r.process.name);
        }
    }

    fn supervise(
        processes: &[Process],
        description: &Description,
        run: &Path,
        running: &mut Vec<Running>,
    ) -> Result<Ended> {
        let seconds = match std::env::var("FI_STACK_READY_SECS") {
            Ok(v) => v
                .parse()
                .map_err(|_| "FI_STACK_READY_SECS is not a number of seconds")?,
            Err(_) => 600,
        };
        let deadline = Instant::now() + Duration::from_secs(seconds);
        for p in processes {
            for name in &p.after {
                let file = processes
                    .iter()
                    .find(|q| &q.name == name)
                    .and_then(|q| q.ready_file.clone())
                    .ok_or("unordered stack")?;
                if let Some(ended) = wait_ready(name, &file, running, deadline)? {
                    return Ok(ended);
                }
            }
            running.push(start(p, description, run)?);
        }
        for p in processes {
            if let Some(file) = &p.ready_file {
                if let Some(ended) = wait_ready(&p.name, file, running, deadline)? {
                    return Ok(ended);
                }
            }
        }
        let record = serde_json::json!({
            "network": description.name(),
            "description": description.path(),
            "run": run,
            "pid": std::process::id(),
            "processes": running.iter().map(|r| serde_json::json!({
                "name": r.process.name,
                "pid": r.child.id(),
                "exe": r.process.exe,
                "args": r.process.args,
                "ready_file": r.process.ready_file,
                "log": r.log,
            })).collect::<Vec<_>>(),
        });
        let path = run.join("stack.json");
        let staged = run.join("stack.json.new");
        fs::write(&staged, serde_json::to_vec_pretty(&record).map_err(text)?).map_err(text)?;
        fs::rename(&staged, &path).map_err(text)?;
        for r in running.iter() {
            match &r.process.ready_file {
                Some(file) => println!("ready {} {}", r.process.name, file.display()),
                None => println!("ready {}", r.process.name),
            }
        }
        println!("up {} stack {}", description.name(), path.display());
        loop {
            if STOP.load(Ordering::SeqCst) {
                return Ok(Ended::Requested);
            }
            if let Some(ended) = exited(running)? {
                return Ok(ended);
            }
            std::thread::sleep(POLL);
        }
    }

    fn up(network: &str, run: &str) -> Result<i32> {
        let run = PathBuf::from(run);
        let run = if run.is_absolute() {
            run
        } else {
            std::env::current_dir().map_err(text)?.join(run)
        };
        let description = Description::read(Path::new(network), Some(&run))?;
        let processes = description.stack()?;
        if processes.is_empty() {
            return Err(format!(
                "{} has no stack.processes",
                description.path().display()
            ));
        }
        for p in &processes {
            if !p.exe.is_file() {
                return Err(format!("{}: no executable {}", p.name, p.exe.display()));
            }
        }
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&run)
            .map_err(|e| format!("new run directory {}: {e}", run.display()))?;
        fs::create_dir(run.join("logs")).map_err(text)?;
        // SAFETY: the handler only stores to an atomic flag.
        unsafe {
            let handler = request_stop as extern "C" fn(libc::c_int) as libc::sighandler_t;
            libc::signal(libc::SIGINT, handler);
            libc::signal(libc::SIGTERM, handler);
        }
        let mut running = Vec::new();
        let ended = supervise(&processes, &description, &run, &mut running);
        stop(&mut running);
        match ended? {
            Ended::Requested => Ok(0),
            Ended::Child(name, status) if status.success() => {
                println!("finished {name}");
                Ok(0)
            }
            Ended::Child(name, status) => {
                eprintln!(
                    "fi-stack: {name} failed ({status}). See {}",
                    run.join("logs").join(format!("{name}.log")).display()
                );
                Ok(1)
            }
            Ended::NotReady(name) => {
                eprintln!("fi-stack: {name} did not become ready");
                Ok(1)
            }
        }
    }

    fn check(network: &str, run: Option<&str>) -> Result<i32> {
        let run = run.map_or_else(|| PathBuf::from("/<RUN_DIR>"), PathBuf::from);
        let description = Description::read(Path::new(network), Some(&run))?;
        description.resolved()?;
        let model = description.model()?;
        let processes = description.stack()?;
        println!(
            "network {} from {}",
            description.name(),
            description.path().display()
        );
        println!("model {model:?}");
        for p in &processes {
            println!(
                "process {} after {:?}: {} {}",
                p.name,
                p.after,
                p.exe.display(),
                p.args.join(" ")
            );
            for (key, value) in &p.env {
                println!("  env {key}={value}");
            }
            if let Some(file) = &p.ready_file {
                println!("  ready {}", file.display());
            }
        }
        Ok(0)
    }

    /// Run the `deploy.steps` of `phase` in order, each to completion.
    fn deploy(network: &str, run: &str, phase: &str) -> Result<i32> {
        use sha2::{Digest, Sha256};
        let run = PathBuf::from(run);
        let run = if run.is_absolute() {
            run
        } else {
            std::env::current_dir().map_err(text)?.join(run)
        };
        let description = Description::read(Path::new(network), Some(&run))?;
        let steps = description.deploy(phase)?;
        if steps.is_empty() {
            return Err(format!("{} has no deploy steps in phase {phase}", description.path().display()));
        }
        for s in &steps {
            if !s.exe.is_file() {
                return Err(format!("{}: no executable {}", s.name, s.exe.display()));
            }
        }
        if !run.is_dir() {
            fs::DirBuilder::new()
                .mode(0o700)
                .create(&run)
                .map_err(|e| format!("new run directory {}: {e}", run.display()))?;
        }
        fs::create_dir_all(run.join("logs")).map_err(text)?;
        let record = run.join(format!("deploy-{phase}.json"));
        if record.exists() {
            return Err(format!("{} exists: phase {phase} already ran in this directory", record.display()));
        }
        let mut done = Vec::new();
        let mut code = 0;
        for s in &steps {
            let log = run.join("logs").join(format!("{}.log", s.name));
            if log.exists() {
                return Err(format!("{} exists: two phases name step {}", log.display(), s.name));
            }
            let out = fs::File::create(&log).map_err(|e| format!("{}: {e}", log.display()))?;
            let err = out.try_clone().map_err(text)?;
            println!("step {} {} {}", s.name, s.exe.display(), s.args.join(" "));
            let status = Command::new(&s.exe)
                .args(&s.args)
                .envs(&s.env)
                .env(dreggference_node::network::ENV, description.path())
                .env(dreggference_node::network::RUN_ENV, &run)
                .current_dir(&run)
                .stdin(Stdio::null())
                .stdout(out)
                .stderr(err)
                .status()
                .map_err(|e| format!("start {} ({}): {e}", s.name, s.exe.display()))?;
            let created = match (&s.creates, status.success()) {
                (Some(file), true) => match fs::read(file) {
                    Ok(bytes) if !bytes.is_empty() => Some((file, Sha256::digest(&bytes))),
                    _ => {
                        eprintln!("fi-stack: {} exited 0 without writing {}", s.name, file.display());
                        code = 1;
                        None
                    }
                },
                _ => None,
            };
            done.push(serde_json::json!({
                "name": s.name, "exe": s.exe, "args": s.args, "env": s.env,
                "status": status.code(), "log": log,
                "creates": s.creates, "sha256": created.map(|(_, d)| d.iter().map(|b| format!("{b:02x}")).collect::<String>()),
            }));
            if !status.success() {
                eprintln!("fi-stack: {} failed ({status}). See {}", s.name, log.display());
                code = 1;
            }
            if code != 0 {
                break;
            }
            println!("done {}", s.name);
        }
        let body = serde_json::json!({"network": description.name(), "phase": phase, "ok": code == 0, "steps": done});
        fs::write(&record, serde_json::to_vec_pretty(&body).map_err(text)?)
            .map_err(|e| format!("{}: {e}", record.display()))?;
        println!("deploy {} phase {phase} {} {}", description.name(), if code == 0 { "ok" } else { "failed" }, record.display());
        Ok(code)
    }

    pub fn main() -> i32 {
        let args: Vec<String> = std::env::args().skip(1).collect();
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let outcome = match args.as_slice() {
            ["up", network, run] => up(network, run),
            ["check", network] => check(network, None),
            ["check", network, run] => check(network, Some(run)),
            ["deploy", network, run] => deploy(network, run, "deploy"),
            ["deploy", network, run, phase] => deploy(network, run, phase),
            _ => {
                eprintln!(
                    "usage: fi-stack up NETWORK.json NEW_RUN_DIR\n       fi-stack check NETWORK.json [RUN_DIR]\n       fi-stack deploy NETWORK.json RUN_DIR [PHASE]"
                );
                return 2;
            }
        };
        match outcome {
            Ok(code) => code,
            Err(e) => {
                eprintln!("fi-stack: {e}");
                1
            }
        }
    }
}

#[cfg(unix)]
fn main() {
    std::process::exit(stack::main());
}

#[cfg(not(unix))]
fn main() {
    eprintln!("fi-stack currently requires a Unix host.");
    std::process::exit(1);
}
