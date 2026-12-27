// Included by the lease crate's program tests. Exercise the actual generated
// functions with fresh callbacks. Reconstruct a source tree from *observed*
// branches and interrupts, independently of Lean's sharing choices.
use std::collections::BTreeSet;
use std::fmt::Write;
use std::{fs, path::Path, process::Command};

// The settlement of a SolanaSquared batch, which solana-squared-runtime compiles as it is here.
mod settlement {
    include!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../panzk/crates/solana-squared-runtime/src/l1_settlement.rs"
    ));
}

type Ask<'a> = dyn FnMut(&'static str) -> Result<bool, &'static str> + 'a;
type Runner = fn(&mut Ask<'_>) -> Result<bool, &'static str>;

#[derive(Default)]
struct Audit {
    paths: String,
    lean: String,
    cuts: usize,
}

// Bind labels in the proof to the variants clients actually match on.
fn label(op: impl std::fmt::Debug, name: &'static str) -> &'static str {
    assert!(name.bytes().all(|b| b.is_ascii_alphabetic()));
    let mut variant = name.to_owned();
    variant[..1].make_ascii_uppercase();
    assert_eq!(variant, format!("{op:?}"));
    name
}

fn run_worker(ask: &mut Ask<'_>) -> Result<bool, &'static str> {
    let mut seen = Vec::new();
    let verdict = worker(|op| {
        let reply = ask(label(op, op.name()));
        if let Some(v) = visible(op) {
            seen.push((v, reply));
        }
        reply
    });
    // Replaying the visible prefix must call exactly the observer's operations.
    // An interruption at the hidden probe can leave the observer waiting.
    let mut input = seen.into_iter();
    let projected = observer(|op| match input.next() {
        Some((expected, reply)) => {
            assert_eq!(op, expected);
            reply
        }
        None => Err("hidden"),
    });
    assert!(input.next().is_none());
    if verdict == Err("hasWire") {
        assert_eq!(projected, Err("hidden"));
    } else {
        assert_eq!(projected, verdict);
    }
    verdict
}

impl Audit {
    fn explore(
        &mut self,
        role: &str,
        history: &mut Vec<(&'static str, bool)>,
        run: Runner,
        ops: &mut BTreeSet<&'static str>,
    ) -> String {
        let mut remaining = history.iter();
        let mut cut = None;
        let outcome = run(&mut |op| {
            assert_eq!(cut, None, "operation after interruption");
            match remaining.next() {
                Some(&(expected, answer)) => {
                    assert_eq!(op, expected);
                    Ok(answer)
                }
                None => {
                    cut = Some(op);
                    Err(op)
                }
            }
        });
        assert_eq!(remaining.next(), None, "early termination");
        match outcome {
            Ok(verdict) => {
                assert_eq!(cut, None);
                self.paths.push_str(role);
                for &(op, b) in history.iter() {
                    write!(self.paths, " {}{op}", if b { '+' } else { '-' }).unwrap();
                }
                let end = if verdict { "done" } else { "refuse" };
                writeln!(self.paths, " {end}").unwrap();
                format!(".{end}")
            }
            Err(op) => {
                assert_eq!(cut, Some(op));
                ops.insert(op);
                self.cuts += 1;
                let mut child = |b| {
                    history.push((op, b));
                    let result = self.explore(role, history, run, ops);
                    history.pop();
                    result
                };
                let yes = child(true);
                let no = child(false);
                format!(".step .{op} ({yes}) ({no})")
            }
        }
    }

    fn compare(&mut self, role: &str, ns: &str, source: &str, run: Runner) {
        let mut ops = BTreeSet::new();
        let tree = self.explore(role, &mut vec![], run, &mut ops);
        writeln!(
            self.lean,
            "example : ({tree} : Program {ns}.Op) = {source} := by decide +kernel"
        )
        .unwrap();
        for tag in ops {
            writeln!(
                self.lean,
                "example : {ns}.Op.{tag}.name = \"{tag}\" := by decide +kernel"
            )
            .unwrap();
        }
    }

    fn capacity(&mut self) {
        for (name, value) in [
            ("maxGas", MAX_GAS),
            ("maxFee", MAX_FEE),
            ("budget", BUDGET),
            ("margin", SUBMIT_MARGIN),
            ("workerWei", WORKER_WEI),
            ("existingWei", RETRY_WEI),
            ("relayWei", RELAY_WEI),
        ] {
            writeln!(
                self.lean,
                "example : Resources.{name} = {value} := by decide +kernel"
            )
            .unwrap();
        }
        assert_eq!(MAX_GAS * MAX_FEE, WORKER_WEI);
        assert_eq!((RETRY_WEI, RELAY_WEI), (0, 0));
        for base in [0, MAX_FEE - 1, MAX_FEE, u64::MAX] {
            for reserved in [0, BUDGET - WORKER_WEI, BUDGET - WORKER_WEI + 1, u64::MAX] {
                for balance in [
                    0,
                    u128::from(WORKER_WEI - 1),
                    u128::from(WORKER_WEI),
                    u128::MAX,
                ] {
                    let ok = capacity(base, reserved, balance);
                    assert_eq!(
                        ok,
                        base < MAX_FEE
                            && reserved <= BUDGET
                            && u128::from(WORKER_WEI) <= u128::from(BUDGET - reserved).min(balance)
                    );
                    writeln!(self.lean, "example : Resources.capacity {base} {reserved} {balance} = {ok} := by decide +kernel").unwrap();
                }
            }
        }
    }
}

// Cargo runs this check directly. activities/build.sh has already compiled
// the same Lean modules, so its standalone rustc --test invocation reuses
// those oleans. Neither choice trusts test expectations in generated.rs.
fn kernel(audit: Audit) {
    let project = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let source = project.join("activities");
    let prepared = option_env!("DWW_ACTIVITY_CHECK_DIR");
    let out = match (prepared, option_env!("OUT_DIR")) {
        (Some(dir), _) => Path::new(dir).to_owned(),
        (None, Some(dir)) => Path::new(dir).join("lease-control"),
        (None, None) => panic!("use cargo test or activities/build.sh"),
    };
    fs::create_dir_all(&out).unwrap();
    let modules = match prepared {
        Some(_) => std::env::var_os("LEAN_PATH").expect("activities/build.sh sets LEAN_PATH"),
        None => out.clone().into_os_string(),
    };
    let lean = |cwd: &Path| {
        let mut cmd = Command::new("lean");
        cmd.current_dir(cwd)
            .env("LEAN_PATH", &modules)
            .args(["+leanprover/lean4:v4.37.1", "-j2"]);
        cmd
    };
    if prepared.is_none() {
        let inputs = project.join("docs/notes");
        for (dir, modules) in [
            (&inputs, &["ExitLiquidity", "RecoveryRights"][..]),
            (
                &source,
                &[
                    "Core",
                    "Native",
                    "Lease",
                    "Resources",
                    "Projection",
                    "Delivery",
                    "Settlement",
                    "Main",
                ][..],
            ),
        ] {
            for module in modules {
                let status = lean(dir)
                    .arg("-o")
                    .arg(out.join(format!("{module}.olean")))
                    .arg(format!("{module}.lean"))
                    .status()
                    .unwrap();
                assert!(status.success(), "failed to check {module}.lean");
            }
        }
    }
    fs::write(out.join("Artifact.lean"), audit.lean).unwrap();
    assert!(lean(&out).arg("Artifact.lean").status().unwrap().success());
    let expected = match prepared {
        Some(_) => fs::read(out.join("paths")).unwrap(),
        None => {
            let paths = lean(&source)
                .args(["--run", "Main.lean", "paths"])
                .output()
                .unwrap();
            assert!(paths.status.success());
            paths.stdout
        }
    };
    assert_eq!(audit.paths.as_bytes(), expected);
}

#[test]
fn native_calls_match_lean() {
    let mut audit = Audit::default();
    audit.lean.push_str("import Main\nopen Activity\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n");
    audit.compare("worker", "Lease", "Lease.worker", run_worker);
    audit.compare("relay", "Lease", "Lease.relay", |f| {
        relay(|op| {
            assert_eq!(op.name(), WorkerOp::from(op).name());
            f(label(op, op.name()))
        })
    });
    audit.compare("deliver", "Delivery", "Delivery.deliver", |f| {
        deliver(|op| f(label(op, op.name())))
    });
    audit.compare("observer", "Lease", "Projection.observer", |f| {
        observer(|op| f(label(op, op.name())))
    });
    audit.compare("worked", "Settlement", "Settlement.worked", |f| {
        settlement::worked(|op| f(label(op, op.name())))
    });
    audit.compare("kept", "Settlement", "Settlement.kept", |f| {
        settlement::kept(|op| f(label(op, op.name())))
    });
    audit.compare("prepare", "Settlement", "Settlement.prepare", |f| {
        settlement::prepare(|op| f(label(op, op.name())))
    });
    audit.compare("clean", "Settlement.Clean", "Settlement.Clean.driver", |f| {
        settlement::clean(|op| f(label(op, op.name())))
    });
    audit.capacity();
    eprintln!(
        "Rust visited {} terminal traces and {} interrupted dispatches.",
        audit.paths.lines().count(),
        audit.cuts
    );
    kernel(audit);
}

#[test]
fn committed_effect_survives_interruptions_at_publication_and_hidden_probe() {
    // The callback carries the host's log across three fresh invocations.
    // Make the hidden probe itself leave an observable read in that log.
    let mut events = Vec::new();
    let mut selected = false;
    let mut sent = false;
    for cut in [Some("persistClaim"), Some("hasWire"), None] {
        let start = events.len();
        let verdict = run_worker(&mut |op| {
            events.push(op);
            let reply = match op {
                "finished" | "early" | "expiredUnpaid" | "known" => false,
                "claim" => selected,
                "persistClaim" => {
                    assert!(!selected);
                    selected = true;
                    true
                }
                "receipt" => sent,
                "broadcast" => {
                    assert!(selected && !sent);
                    sent = true;
                    true
                }
                _ => true,
            };
            if Some(op) == cut {
                Err(op)
            } else {
                Ok(reply)
            }
        });
        assert_eq!(events[start], "finished");
        assert!(selected);
        assert_eq!(verdict, cut.map_or(Ok(true), Err));
        if let Some(expected) = cut {
            assert_eq!(events.last(), Some(&expected));
            assert!(!sent);
        }
    }
    assert_eq!(events.iter().filter(|&&op| op == "sign").count(), 1);
    assert_eq!(events.iter().filter(|&&op| op == "readClaim").count(), 2);
    assert_eq!(events.iter().filter(|&&op| op == "hasWire").count(), 2);
    assert!(sent && events.ends_with(&["succeeded", "paidSafe", "settled"]));
}
