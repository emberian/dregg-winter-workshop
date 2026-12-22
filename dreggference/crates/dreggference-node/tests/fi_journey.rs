// SPDX-License-Identifier: AGPL-3.0-or-later
//! The paid journey on the local stack, as separate processes.
//!
//! The test starts the roles of `dreggference/web/ops/network/local.json`
//! (a funding peer and an operator), then runs the buyer and the
//! settlement commands of `market-node` as child processes and reads what
//! they print and retain. Nothing here needs a GPU or the 429 MB registered
//! model: the description selects the generated four-layer model, and every
//! role derives its registration (commitment and plan) from the same seed.
//! The profile is `DREGG_INFERENCE_PROFILE=signed-replay`: the operator
//! signs each step and the buyer recomputes it in full before paying.
//!
//! The steps, and what each stands in for on a public network:
//!
//! 1. **Bring-up.** The test starts `funding-peer` and `operator` on
//!    loopback iroh endpoints of one host. Deployed, each role is its own
//!    systemd unit on its own machine, and the operator's `provider` entry
//!    reaches buyers through a roster. Here the test copies that entry to
//!    the roster file the description names.
//! 2. **Funds arrive in a shielded wallet.** `prepare-buy` settles the local
//!    auction fixture for the fixed buyer wallet 42 and finds 140 quote
//!    units in its shielded notes. On a public network these would be the
//!    proceeds of a settled auction or a deposit to the pool.
//! 3. **A lease is paid for.** The same command accepts the operator's
//!    signed offer, funds a 3-tick channel of 9 units and orders that
//!    funding on the ledger. The ledger is the ordered local D12 ledger in
//!    the run directory, with a manual clock at slot 20. It stands in for
//!    the pool program on a chain and that chain's slots.
//! 4. **A second buyer is turned away while the lease is live.** The
//!    operator serves one lease at a time and answers wallet 44 with no
//!    offer. Before the first lease it answers the same question with one.
//!    The funded order has no result yet, and reopening it under the
//!    stapled profile is refused: an order keeps the profile it was funded
//!    under.
//! 5. **Inference is bought.** `resume-buy` sends the prompt, replays the
//!    operator's signed step with its own weights and pays one tick. The
//!    first attempt is cut right after it records its admitted step (exit
//!    76) and leaves no result; the second finishes on the same lease,
//!    reconnecting past the first response and the first payment
//!    acknowledgement the operator drops. The test replays the retained
//!    receipt in-process with the same weights and reads the same token.
//! 6. **The worker withdraws.** With serving stopped and the buyer's order
//!    directory moved away, the operator's compact wallet claims its 3 units
//!    through a payout host on the ledger, which refuses a full payout. The
//!    pool's vault falls by exactly 3. On a Pool5 network the worker keeps or
//!    withdraws its earnings on chain instead (`tests/market_pool5.rs`).
//! 7. **The buyer recovers its change.** `recover-balance` finds the
//!    accepted close in the ordered history: 3 paid, 6 of the reservation
//!    refunded, 131 change, 137 left of the 140.
//! 8. **The buyer exports and checks a receipt.** `export-notice` writes a
//!    `.notice` file and prints its SHA-256. The test checks the digest and
//!    verifies the file with `dsig_calltree::notice::verify`, the function
//!    the web Activity tab runs (as `dregg_notice.wasm`). The same file with
//!    one byte changed does not verify.
//!
//! Identities are fixtures throughout: wallets 42, 43 and 44 are fixed
//! seeds, and the deployment scope, asset and expected proceeds are the
//! workshop constants of the description.
#![cfg(unix)]

use dreggference_node::{
    network::{self, Description, Process},
    paid_service::PaidModel,
    receipt_pq::ReceiptPqKey,
};
use dreggference_wire::dregg_id::ed448::Ed448SigningKey;
use dreggference_sdk::{
    calltree_delivery::issuer::notice, dreggfi_router::local_market::LocalMarket,
};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::{BufRead, BufReader, Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    sync::{
        atomic::{AtomicBool, Ordering},
        Arc, Mutex,
    },
    thread::JoinHandle,
    time::{Duration, Instant},
};

pub(crate) const NODE: &str = env!("CARGO_BIN_EXE_market-node");
pub(crate) const GRANT: &str = env!("CARGO_BIN_EXE_market-grant");
pub(crate) const LOCAL: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../web/ops/network/local.json"
);
const PROMPT: [u32; 2] = [3, 4];
const ASSET: [u8; 32] = [9; 32];

/// Variables a caller's shell may carry that change what a role does.
const CLEARED: &[&str] = &[
    "DREGG_FUNDING_PEER",
    "DREGG_LISTEN",
    "DREGG_ADVERTISE",
    "DREGG_LOCAL_BUYER",
    "DREGG_LOCAL_WORKER",
    "DREGG_DROP_FIRST_RESPONSE",
    "DREGG_STOP_AFTER_RESPONSE",
    "DREGG_DROP_FIRST_PAYMENT",
    "DREGG_OPERATOR_DIR",
    "DREGG_OPERATOR_PAYMENT",
    "DREGG_OPERATOR_PIN",
    "DREGG_CUT_BUYER_ADMISSION",
    "DREGG_TEST_FUNDING_CUT",
    "DREGG_CUT_PAYOUT_COMMIT",
    "DREGG_CUT_PAYOUT_INTENT",
    "DREGG_MARKET_ROOT",
    "DREGG_BUYER_HEAD",
    "DREGG_AUCTION_TIER",
    "DREGG_INFERENCE_STATUS",
    "DREGG_NETWORK",
    "FI_RUN",
    "EARNED_EXIT",
    "DREGG_OPEN_RUN",
];

pub(crate) fn base(exe: &str) -> Command {
    let mut command = Command::new(exe);
    for name in CLEARED {
        command.env_remove(name);
    }
    command
        .env("DREGG_INFERENCE_PROFILE", "signed-replay")
        .env("RAYON_NUM_THREADS", "2")
        .env("DSIG_THREADS", "2")
        .stdin(Stdio::null());
    command
}

pub(crate) fn alive(pid: u32) -> bool {
    // SAFETY: signal 0 delivers nothing. It only reports whether the pid exists.
    unsafe { libc::kill(pid as libc::pid_t, 0) == 0 }
}

pub(crate) fn wait_within(child: &mut Child, limit: Duration, what: &str) -> ExitStatus {
    let deadline = Instant::now() + limit;
    loop {
        if let Some(status) = child.try_wait().unwrap() {
            return status;
        }
        if Instant::now() >= deadline {
            let _ = child.kill();
            let _ = child.wait();
            panic!("{what} did not finish within {limit:?}");
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// `market-grant` with `args`; its standard output.
pub(crate) fn grant_tool(args: &[&str]) -> String {
    let out = base(GRANT).args(args).output().unwrap();
    assert!(
        out.status.success(),
        "market-grant {}: {}",
        args.join(" "),
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

/// The value after `name ` on a line of `market-grant` output.
pub(crate) fn field(out: &str, name: &str) -> String {
    out.lines()
        .find_map(|l| l.strip_prefix(name)?.strip_prefix(' '))
        .unwrap_or_else(|| panic!("no {name} in {out}"))
        .to_owned()
}

/// What the owner of the local network and its operator set up before the stack starts (the
/// runbook's `### Names and grants`): the serving root's key, here the workshop network's
/// fixture root, whose pin local.json takes from `SERVE_ROOT`; the operator's worker seed, its
/// registry entry (`offer.json`) and the root's grant to serve model 1 (`serve.grant`), in
/// `dir/offer`, which local.json's operator takes from `OPERATOR_OFFER`. Sets both variables
/// for every process this test starts and returns the operator's receipt key.
pub(crate) fn provision(dir: &Path) -> ReceiptPqKey {
    let offer = dir.join("offer");
    fs::create_dir_all(&offer).unwrap();
    let root = dir.join("serve-root.key");
    fs::write(&root, [0x52; 32]).unwrap();
    let pin = field(&grant_tool(&["show", "--key", text(&root)]), "pin");
    let worker = offer.join("worker.key");
    grant_tool(&["worker-key", "--out", text(&worker)]);
    let expires = (std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
        + 3600)
        .to_string();
    let (program, genesis) = ("01".repeat(32), "02".repeat(32));
    grant_tool(&[
        "serve", "--root-key", text(&root), "--worker-key", text(&worker), "--program", &program,
        "--genesis", &genesis, "--model-id", "1", "--expires", &expires, "--out",
        text(&offer.join("serve.grant")),
    ]);
    let terms = serde_json::json!({
        "operator": "05".repeat(32), "model_id": 1,
        "model_root": "04".repeat(32), "model_sha256": "05".repeat(32),
    });
    fs::write(offer.join("offer.json"), serde_json::to_vec(&terms).unwrap()).unwrap();
    std::env::set_var("SERVE_ROOT", &pin);
    std::env::set_var("OPERATOR_OFFER", &offer);
    let seed: [u8; 57] = fs::read(&worker).unwrap().try_into().unwrap();
    ReceiptPqKey::from_ed448(&Ed448SigningKey::from_seed(seed))
}

/// The roles of a description's `stack` section, started in order by this test and stopped when
/// dropped. A role that exits by itself stops the others.
pub(crate) struct Stack {
    stop: Arc<AtomicBool>,
    supervisor: Option<JoinHandle<i32>>,
    lines: Arc<Mutex<Vec<String>>>,
    pub(crate) errors: Arc<Mutex<String>>,
}

/// `description` with `${BIN}` replaced by the directory of the built `market-node`: the reader
/// takes the directory of the running executable, which is this test's.
pub(crate) fn beside_node(description: &Path, dir: &Path) -> PathBuf {
    let bin = Path::new(NODE).parent().unwrap();
    let text = fs::read_to_string(description).unwrap().replace("${BIN}", text(bin));
    fs::create_dir_all(dir).unwrap();
    let path = dir.join("network.json");
    fs::write(&path, text).unwrap();
    path
}

impl Stack {
    pub(crate) fn up(description: &Path, run: &Path) -> Self {
        let description = beside_node(description, &run.with_extension("network"));
        let description = Description::read(&description, Some(run)).unwrap();
        let processes = description.stack().unwrap();
        assert!(!processes.is_empty(), "no stack.processes");
        fs::create_dir(run).unwrap();
        fs::create_dir(run.join("logs")).unwrap();
        let (stop, lines) = (Arc::new(AtomicBool::new(false)), Arc::new(Mutex::new(Vec::new())));
        let errors = Arc::new(Mutex::new(String::new()));
        let run = run.to_owned();
        let (halt, said, failed) = (stop.clone(), lines.clone(), errors.clone());
        let supervisor = std::thread::spawn(move || {
            let mut running = Vec::new();
            let ended = supervise(&processes, &description, &run, &mut running, &halt, &said);
            for (role, child) in running.iter_mut().rev() {
                if matches!(child.try_wait(), Ok(None)) {
                    // SAFETY: the pid is a live child of this process that has not been waited for.
                    unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) };
                    let deadline = Instant::now() + Duration::from_secs(10);
                    while matches!(child.try_wait(), Ok(None)) && Instant::now() < deadline {
                        std::thread::sleep(Duration::from_millis(20));
                    }
                    let _ = child.kill();
                    let _ = child.wait();
                }
                said.lock().unwrap().push(format!("stopped {role}"));
            }
            match ended {
                Ok(()) => 0,
                Err(error) => {
                    *failed.lock().unwrap() = error;
                    1
                }
            }
        });
        Self { stop, supervisor: Some(supervisor), lines, errors }
    }

    pub(crate) fn lines(&self) -> Vec<String> {
        self.lines.lock().unwrap().clone()
    }

    /// Wait for a recorded line, or for the stack to end.
    pub(crate) fn wait_line(&mut self, prefix: &str, limit: Duration) -> Result<String, Option<i32>> {
        let deadline = Instant::now() + limit;
        loop {
            let ended = self.supervisor.as_ref().is_none_or(JoinHandle::is_finished);
            if let Some(line) = self.lines().into_iter().find(|l| l.starts_with(prefix)) {
                return Ok(line);
            }
            if ended {
                return Err(self.supervisor.take().and_then(|s| s.join().ok()));
            }
            assert!(
                Instant::now() < deadline,
                "the stack recorded no {prefix:?} line within {limit:?}: {:?}",
                self.lines()
            );
            std::thread::sleep(Duration::from_millis(20));
        }
    }

    /// Wait for the stack to end by itself and return its exit code.
    fn ended(&mut self, limit: Duration) -> Option<i32> {
        let deadline = Instant::now() + limit;
        while self.supervisor.as_ref().is_some_and(|s| !s.is_finished()) {
            assert!(Instant::now() < deadline, "the stack did not end within {limit:?}");
            std::thread::sleep(Duration::from_millis(20));
        }
        self.supervisor.take().and_then(|s| s.join().ok())
    }

    /// Stop every role and return 0, or 1 if one had failed.
    pub(crate) fn stop(&mut self) -> Option<i32> {
        self.stop.store(true, Ordering::SeqCst);
        self.ended(Duration::from_secs(30))
    }
}

impl Drop for Stack {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(supervisor) = self.supervisor.take() {
            let _ = supervisor.join();
        }
    }
}

/// Start each role once the roles it names in `after` have written their ready files, then wait
/// for `halt` or for a role to exit.
fn supervise(
    processes: &[Process],
    description: &Description,
    run: &Path,
    running: &mut Vec<(String, Child)>,
    halt: &AtomicBool,
    said: &Mutex<Vec<String>>,
) -> Result<(), String> {
    let say = |line: String| said.lock().unwrap().push(line);
    let deadline = Instant::now() + Duration::from_secs(600);
    // `None` while everything runs, `Some` once the stack is to end.
    let over = |running: &mut Vec<(String, Child)>| {
        if halt.load(Ordering::SeqCst) {
            return Some(Ok(()));
        }
        running.iter_mut().find_map(|(name, child)| match child.try_wait().unwrap() {
            Some(status) if status.success() => Some(Ok(())),
            Some(status) => Some(Err(format!("{name} failed ({status})"))),
            None => None,
        })
    };
    let ready = |file: &Path| fs::metadata(file).is_ok_and(|m| m.is_file() && m.len() > 0);
    let file_of = |name: &str| {
        processes.iter().find(|p| p.name == name).and_then(|p| p.ready_file.clone())
    };
    let starts = processes.iter().map(|p| (p.after.clone(), Some(p)));
    let last = processes.iter().filter(|p| p.ready_file.is_some()).map(|p| p.name.clone()).collect();
    for (awaited, start) in starts.chain([(last, None)]) {
        for name in awaited {
            let file = file_of(&name).ok_or("a role waits for one without a ready file")?;
            while !ready(&file) {
                if let Some(ended) = over(running) {
                    return ended;
                }
                if Instant::now() >= deadline {
                    return Err(format!("{name} did not become ready"));
                }
                std::thread::sleep(Duration::from_millis(20));
            }
        }
        let Some(p) = start else { break };
        let log = fs::File::create(run.join("logs").join(format!("{}.log", p.name))).unwrap();
        let child = base(text(&p.exe))
            .args(&p.args)
            .envs(&p.env)
            .env(network::ENV, description.path())
            .env(network::RUN_ENV, run)
            .current_dir(run)
            .stdout(log.try_clone().unwrap())
            .stderr(log)
            .spawn()
            .map_err(|e| format!("start {}: {e}", p.name))?;
        say(format!("started {} pid {}", p.name, child.id()));
        running.push((p.name.clone(), child));
    }
    let roles: Vec<_> = processes
        .iter()
        .zip(running.iter())
        .map(|(p, (_, child))| {
            serde_json::json!({
                "name": p.name, "pid": child.id(), "exe": p.exe, "args": p.args,
                "ready_file": p.ready_file, "log": run.join("logs").join(format!("{}.log", p.name)),
            })
        })
        .collect();
    fs::write(run.join("stack.json"), serde_json::json!({ "processes": roles }).to_string()).unwrap();
    say(format!("up {} stack", description.name()));
    loop {
        if let Some(ended) = over(running) {
            return ended;
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// A child of this test that is stopped when dropped.
pub(crate) struct Held(pub(crate) Child);
impl Drop for Held {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

pub(crate) struct Output {
    pub(crate) status: ExitStatus,
    pub(crate) stdout: Vec<u8>,
    pub(crate) stderr: String,
    elapsed: Duration,
}

impl Output {
    pub(crate) fn json(&self) -> Value {
        serde_json::from_slice(&self.stdout)
            .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&self.stdout)))
    }
}

/// One role on the funding host: its working directory and environment.
pub(crate) struct Role<'a> {
    pub(crate) run: &'a Path,
    pub(crate) dir: PathBuf,
    pub(crate) env: Vec<(&'static str, String)>,
}

impl Role<'_> {
    pub(crate) fn command(&self, args: &[&str]) -> Command {
        let mut command = base(NODE);
        command
            .args(args)
            .current_dir(&self.dir)
            .env("DREGG_NETWORK", LOCAL)
            .env("FI_RUN", self.run)
            .envs(self.env.iter().map(|(k, v)| (*k, v.as_str())));
        command
    }

    pub(crate) fn run(&self, args: &[&str], stdin: Option<&[u8]>) -> Output {
        let start = Instant::now();
        let mut child = self
            .command(args)
            .stdin(if stdin.is_some() {
                Stdio::piped()
            } else {
                Stdio::null()
            })
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        if let Some(bytes) = stdin {
            child.stdin.take().unwrap().write_all(bytes).unwrap();
        }
        let mut out = child.stdout.take().unwrap();
        let mut err = child.stderr.take().unwrap();
        let reader = std::thread::spawn(move || {
            let mut bytes = Vec::new();
            out.read_to_end(&mut bytes).unwrap();
            bytes
        });
        let errors = std::thread::spawn(move || {
            let mut text = String::new();
            let _ = err.read_to_string(&mut text);
            text
        });
        let status = wait_within(&mut child, Duration::from_secs(900), args[0]);
        let output = Output {
            status,
            stdout: reader.join().unwrap(),
            stderr: errors.join().unwrap(),
            elapsed: start.elapsed(),
        };
        eprintln!(
            "[{:>7.2?}] market-node {} -> {}",
            output.elapsed,
            args.join(" "),
            output.status
        );
        output
    }

    pub(crate) fn ok(&self, args: &[&str], stdin: Option<&[u8]>) -> Output {
        let output = self.run(args, stdin);
        assert!(
            output.status.success(),
            "market-node {} failed: {}\noperator log:\n{}",
            args.join(" "),
            output.stderr,
            fs::read_to_string(self.run.join("logs/operator.log")).unwrap_or_default()
        );
        output
    }
}

pub(crate) fn last_word(log: &str, marker: &str) -> String {
    log.lines()
        .find(|l| l.contains(marker))
        .and_then(|l| l.split_whitespace().last())
        .unwrap_or_else(|| panic!("no {marker:?} in:\n{log}"))
        .to_owned()
}

pub(crate) fn wait_file(path: &Path, owner: &mut Child, limit: Duration) {
    let deadline = Instant::now() + limit;
    while !fs::metadata(path).is_ok_and(|m| m.len() > 0) {
        assert!(
            owner.try_wait().unwrap().is_none(),
            "process exited before writing {}",
            path.display()
        );
        assert!(Instant::now() < deadline, "no {}", path.display());
        std::thread::sleep(Duration::from_millis(20));
    }
}

pub(crate) fn text(path: &Path) -> &str {
    path.to_str().unwrap()
}

#[test]
pub fn funded_signed_replay_purchase_settles_on_the_local_stack() {
    let started = Instant::now();
    let tmp = tempfile::tempdir().unwrap();
    let run = tmp.path().canonicalize().unwrap().join("run");
    let description: Value = serde_json::from_slice(&fs::read(LOCAL).unwrap()).unwrap();
    let seed = description["market"]["model"]["synthetic"]["seed"]
        .as_u64()
        .expect("local.json selects the synthetic model");
    let operator_key = provision(&tmp.path().canonicalize().unwrap().join("owner"));

    // The description is complete: every variable in every section resolves.
    std::env::set_var("FI_WEB_ROOT", tmp.path());
    let local = beside_node(Path::new(LOCAL), &tmp.path().join("check"));
    let local = Description::read(&local, Some(&run)).unwrap();
    local.resolved().unwrap();
    let order: Vec<_> = local.stack().unwrap().into_iter().map(|p| (p.name, p.after)).collect();
    assert_eq!(
        order,
        [("funding-peer".into(), vec![]), ("operator".into(), vec!["funding-peer".to_owned()])]
    );

    // 1. Bring-up. The operator loses its first response and its first
    // payment acknowledgement (DREGG_DROP_FIRST_*), as a cut connection would.
    let mut cut = description.clone();
    let operator_role = cut["stack"]["processes"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|p| p["name"] == "operator")
        .unwrap();
    for name in ["DREGG_DROP_FIRST_RESPONSE", "DREGG_DROP_FIRST_PAYMENT"] {
        operator_role["env"][name] = "1".into();
    }
    let cut_description = tmp.path().canonicalize().unwrap().join("local-cut.json");
    fs::write(&cut_description, serde_json::to_vec(&cut).unwrap()).unwrap();
    let mut stack = Stack::up(&cut_description, &run);
    if let Err(code) = stack.wait_line("up local ", Duration::from_secs(300)) {
        panic!(
            "the stack ended with {code:?}: {:?}\n{}\noperator log:\n{}",
            stack.lines(),
            stack.errors.lock().unwrap(),
            fs::read_to_string(run.join("logs/operator.log")).unwrap_or_default()
        );
    }
    eprintln!("[{:>7.2?}] stack is up", started.elapsed());
    let record: Value = serde_json::from_slice(&fs::read(run.join("stack.json")).unwrap()).unwrap();
    let roles = record["processes"].as_array().unwrap();
    assert_eq!(
        roles
            .iter()
            .map(|p| p["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["funding-peer", "operator"]
    );
    let pids: Vec<u32> = roles
        .iter()
        .map(|p| p["pid"].as_u64().unwrap() as u32)
        .collect();
    assert!(pids.iter().all(|&pid| alive(pid)));
    let provider = fs::read_to_string(run.join("operator/provider")).unwrap();
    let [endpoint, operator_hash, _payee] = provider.split_whitespace().collect::<Vec<_>>()[..]
    else {
        panic!("unexpected provider entry {provider:?}");
    };
    assert!(endpoint.starts_with("iroh://"), "{provider}");
    // The roster a buyer trusts. A registry or an operator's page elsewhere.
    let directory = run.join("directory");
    fs::write(&directory, &provider).unwrap();

    fs::create_dir(run.join("keys")).unwrap();
    fs::create_dir(run.join("buyer")).unwrap();
    let buyer = Role {
        run: &run,
        dir: run.join("buyer"),
        env: vec![("DREGG_BUYER_HEAD", text(&run.join("keys/head")).into())],
    };
    let second = Role {
        run: &run,
        dir: run.join("buyer"),
        env: vec![
            ("DREGG_BUYER_HEAD", text(&run.join("keys/second")).into()),
            ("DREGG_LOCAL_BUYER", "44".into()),
        ],
    };
    // `-` as DIRECTORY reads the roster file the description names.
    assert_eq!(
        description["market"]["roster"]["file"], "${RUN}/directory",
        "local.json names the roster this test publishes"
    );
    let roster = "-";

    // Before any lease the operator quotes 3 ticks at 3 units to wallet 44.
    let quoted = second.ok(&["quotes", "3", "6", "12", roster], None).json();
    assert_eq!(quoted["held"], false, "{quoted}");
    let offers = quoted["offers"].as_array().unwrap();
    assert_eq!(offers.len(), 1, "{quoted}");
    assert_eq!(offers[0]["operator"], operator_hash);
    assert_eq!(offers[0]["unit_price"], 3);
    assert_eq!(offers[0]["reserved"], 9);

    // 2 and 3. Funds arrive and pay for a 3-tick lease.
    let prepared = buyer.ok(
        &["prepare-buy", "-", "order", "3,4", "1", "3", "6", "12", roster],
        None,
    );
    let pin = last_word(&prepared.stderr, "Retain ledger pin");
    let leaf = last_word(&prepared.stderr, "Channel leaf");
    assert!(
        prepared.stderr.contains("at 3 quote per step"),
        "{}",
        prepared.stderr
    );
    let reserve = buyer.ok(&["check-reserve", "order"], None).json();
    assert_eq!(reserve["operation"], "funded_reservation", "{reserve}");
    assert_eq!(reserve["recovered"], 140, "{reserve}");
    assert_eq!(reserve["reserved"], 9, "{reserve}");
    assert_eq!(reserve["change"], 131, "{reserve}");
    assert_eq!(reserve["capacity"], 3, "{reserve}");
    assert_eq!(reserve["price"], 3, "{reserve}");

    // 4. While that lease is live the operator has nothing for a second buyer.
    let head = fs::read(run.join("ledger/market-head")).unwrap();
    let capacity = fs::read(run.join("operator/capacity.v2")).unwrap();
    let refused = second.run(
        &["prepare-buy", "-", "second", "3,4", "1", "3", "6", "12", roster],
        None,
    );
    assert!(!refused.status.success());
    assert!(
        refused
            .stderr
            .contains("no pinned provider offered the complete lease"),
        "{}",
        refused.stderr
    );
    assert!(refused.stdout.is_empty());
    assert!(!run.join("buyer/second").exists());
    assert!(!run.join("keys/second").exists());
    assert_eq!(fs::read(run.join("ledger/market-head")).unwrap(), head);
    assert_eq!(fs::read(run.join("operator/capacity.v2")).unwrap(), capacity);

    // The funded order is not yet a result, and it keeps the profile it was
    // funded under: reopening it as the stapled profile is refused.
    let early = buyer.run(&["recover-result", "-", "order"], None);
    assert!(!early.status.success() && early.stdout.is_empty());
    let stapled = Role {
        run: &run,
        dir: run.join("buyer"),
        env: vec![
            ("DREGG_BUYER_HEAD", text(&run.join("keys/head")).into()),
            ("DREGG_INFERENCE_PROFILE", "stapled".into()),
        ],
    };
    let downgraded = stapled.run(&["check-reserve", "order"], None);
    assert!(!downgraded.status.success() && downgraded.stdout.is_empty());
    assert!(
        downgraded.stderr.contains("changed order or wallet"),
        "{}",
        downgraded.stderr
    );

    // 5. Inference: one verified token for the prompt. The buyer is cut off
    // right after it records its first admitted step (exit 76). The order is
    // not yet a result; the next resume-buy finishes it on the same lease,
    // reconnecting past the response and the payment acknowledgement the
    // operator drops.
    let mut cut = buyer.command(&["resume-buy", "-", "order"]);
    let cut = cut
        .env("DREGG_CUT_BUYER_ADMISSION", "1")
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .output()
        .unwrap();
    assert_eq!(cut.status.code(), Some(76), "{}", String::from_utf8_lossy(&cut.stderr));
    let incomplete = buyer.run(&["recover-result", "-", "order"], None);
    assert!(!incomplete.status.success() && incomplete.stdout.is_empty());
    assert!(
        incomplete
            .stderr
            .contains("purchase has no completely acknowledged result"),
        "{}",
        incomplete.stderr
    );
    let bought = buyer.ok(&["resume-buy", "-", "order"], None);
    let result = bought.json();
    assert_eq!(result["profile"], "signed-replay", "{result}");
    assert_eq!(result["buyer_resumed"], true, "{result}");
    assert!(result["reconnects"].as_u64().unwrap() >= 1, "{result}");
    assert_eq!(result["funding"], "local_auction");
    assert_eq!(result["budget"], 12);
    assert_eq!(result["prompt"], serde_json::json!(PROMPT));
    let tokens: Vec<u32> = serde_json::from_value(result["tokens"].clone()).unwrap();
    assert_eq!(tokens.len(), 1, "{result}");
    assert!(
        bought
            .stderr
            .contains("Verified step 1 of 1; earned 3 quote units"),
        "{}",
        bought.stderr
    );
    let projected = &result["projected_accounting"];
    assert_eq!(projected["workers"][0]["paid"], 3, "{result}");
    assert_eq!(
        projected["buyer"],
        serde_json::json!({"recovered": 140, "reserved": 9, "change": 131, "paid": 3,
            "fees": 0, "refunded": 6, "remaining": 137}),
        "{result}"
    );
    assert_eq!(
        fs::read(run.join("buyer/order/result.json")).unwrap(),
        serde_json::to_vec_pretty(&result).unwrap()
    );

    // The buyer retained the operator's signed step. A holder of the weights
    // replays it: same registration, same prompt, same nonces, same token.
    let receipt = fs::read(
        run.join("buyer/order")
            .join(format!("buyer-{operator_hash}.step-0.receipt")),
    )
    .unwrap();
    assert_eq!(receipt.len(), 2732);
    assert!(receipt.starts_with(b"DRGRPL01"));
    assert_eq!(
        bs58::encode(operator_key.pk_hash()).into_string(),
        operator_hash
    );
    let model = PaidModel::synthetic(seed).unwrap();
    let (replayed, _lease) = model
        .recompute_receipts(&PROMPT, 65536, &[receipt.clone()], operator_key.pk())
        .unwrap();
    assert_eq!(replayed, tokens);
    let mut altered = receipt.clone();
    altered[300] ^= 1;
    assert!(model
        .recompute_receipts(&PROMPT, 65536, &[altered], operator_key.pk())
        .is_err());
    // A cold process recovers the same answer from the retained controller.
    let recovered = buyer.ok(&["recover-result", "-", "order"], None).json();
    assert_eq!(recovered["source"], "retained_controller", "{recovered}");
    assert_eq!(recovered["verified_steps"], 1);
    assert_eq!(recovered["tokens"], result["tokens"]);
    eprintln!("[{:>7.2?}] inference verified", started.elapsed());

    // Serving stops before payout. The supervisor ends both roles it started.
    assert_eq!(stack.stop(), Some(0), "{}", stack.errors.lock().unwrap());
    let lines = stack.lines();
    assert!(lines.contains(&"stopped operator".to_owned()), "{lines:?}");
    assert!(
        lines.contains(&"stopped funding-peer".to_owned()),
        "{lines:?}"
    );
    assert!(pids.iter().all(|&pid| !alive(pid)));

    // 6. The worker withdraws through a payout host on the same ledger.
    let host = Role {
        run: &run,
        dir: run.clone(),
        env: vec![],
    };
    let payout_log = fs::File::create(run.join("logs/payout-host.log")).unwrap();
    let mut payout_host = Held(
        host.command(&["compact-payout-host", "127.0.0.1:0", text(&run.join("payout"))])
            .stdout(payout_log.try_clone().unwrap())
            .stderr(payout_log)
            .spawn()
            .unwrap(),
    );
    let payout_peer = run.join("payout/provider");
    wait_file(&payout_peer, &mut payout_host.0, Duration::from_secs(120));
    // The operator's payout signs with the key of its offer directory.
    let operator = Role {
        run: &run,
        dir: run.join("operator"),
        env: vec![(
            "DREGG_OPERATOR_OFFER",
            std::env::var("OPERATOR_OFFER").expect("provision names the offer directory"),
        )],
    };
    let operator_state = run.join("operator");
    // The payout needs nothing of the buyer's: its order directory is away.
    let offline = run.join("keys/offline-order");
    fs::rename(run.join("buyer/order"), &offline).unwrap();
    // A compact host refuses a full payout and returns nothing.
    let full = operator.run(
        &["payout", text(&operator_state), leaf.as_str(), "1", text(&payout_peer)],
        None,
    );
    assert!(!full.status.success() && full.stdout.is_empty(), "{}", full.stderr);
    let withdraw = [
        "compact-payout",
        text(&operator_state),
        leaf.as_str(),
        "1",
        text(&payout_peer),
    ];
    let terminal = operator.ok(&withdraw, None).stdout;
    assert_eq!(terminal.len(), 32);
    assert_eq!(operator.ok(&withdraw, None).stdout, terminal);
    let terminal_pin: [u8; 32] = terminal.clone().try_into().unwrap();
    fs::rename(&offline, run.join("buyer/order")).unwrap();
    assert!(!run.join("buyer/order/exit").exists());
    {
        let market = LocalMarket::open(&run.join("ledger")).unwrap();
        let before = market
            .snapshot(market.predecessor(terminal_pin).unwrap().unwrap())
            .unwrap();
        let after = market.snapshot(terminal_pin).unwrap();
        assert_eq!(
            before.vault_balance(&ASSET) - after.vault_balance(&ASSET),
            3,
            "the vault falls by what the worker earned"
        );
    }
    eprintln!("[{:>7.2?}] worker withdrew", started.elapsed());

    // 7. The buyer recovers its change and the unused reservation.
    let settle = |command: &'static str, file: Option<&'static str>| {
        let mut args = vec![command, "order", "3", "3", "1", pin.as_str()];
        args.extend(file);
        args
    };
    let cold = buyer.ok(&settle("recover-balance", None), None);
    let bill = cold.json();
    assert_eq!(bill["settlement"], "local_worker_withdrawn", "{bill}");
    assert_eq!(bill["unit"], "verified_token");
    assert_eq!(
        bill["accounting"]["workers"][0],
        serde_json::json!({"lease": 1, "ticks": 1, "unit_price": 3, "reserved": 9,
            "paid": 3, "refunded": 6}),
        "{bill}"
    );
    // 131 change from funding plus 6 unused of the 9 reserved.
    assert_eq!(bill["accounting"], *projected, "{bill}");
    let told = buyer.ok(&settle("balance", None), Some(&terminal));
    assert_eq!(told.stdout, cold.stdout);

    // 8. The buyer exports a receipt and checks it as the Activity tab does.
    let exported = buyer
        .ok(&settle("export-notice", Some("order.notice")), None)
        .json();
    let bytes = fs::read(run.join("buyer/order.notice")).unwrap();
    let digest: String = Sha256::digest(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    assert_eq!(exported["sha256"], digest, "{exported}");
    assert_eq!(exported["bytes"], bytes.len());
    assert_eq!(exported["paid"], 3);
    assert_eq!(exported["charge"], bill["charge"]);
    let Ok(verified) = notice::verify(&bytes) else {
        panic!("the exported notice does not verify");
    };
    assert_eq!(verified.manifest.cap, 3);
    for at in [notice::HEADER_BYTES, bytes.len() / 2, bytes.len() - 1] {
        let mut changed = bytes.clone();
        changed[at] ^= 1;
        assert!(
            notice::verify(&changed).is_err(),
            "notice with byte {at} changed still verifies"
        );
    }
    eprintln!("[{:>7.2?}] journey complete", started.elapsed());
}

#[test]
fn stack_stops_the_other_roles_when_one_fails() {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path().canonicalize().unwrap();
    let description = dir.join("net.json");
    fs::write(
        &description,
        serde_json::to_vec(&serde_json::json!({
            "schema": "dreggfi-network/1",
            "network": "failing",
            "stack": { "processes": [
                { "name": "idle", "exe": "/bin/sleep", "args": ["600"] },
                { "name": "failing", "exe": "${BIN}/market-node", "args": ["no-such-command"] },
            ]},
        }))
        .unwrap(),
    )
    .unwrap();
    let mut stack = Stack::up(&description, &dir.join("run"));
    let idle = stack
        .wait_line("started idle pid ", Duration::from_secs(30))
        .unwrap();
    let pid: u32 = idle.split_whitespace().nth(3).unwrap().parse().unwrap();
    assert_eq!(stack.ended(Duration::from_secs(60)), Some(1));
    let lines = stack.lines();
    assert!(lines.contains(&"stopped idle".to_owned()), "{lines:?}");
    assert!(!alive(pid), "idle role {pid} outlived its supervisor");
    let errors = stack.errors.lock().unwrap().clone();
    assert!(errors.contains("failing failed"), "{errors}");
    let log = fs::read_to_string(dir.join("run/logs/failing.log")).unwrap();
    assert!(log.contains("market-node:"), "{log}");
}
