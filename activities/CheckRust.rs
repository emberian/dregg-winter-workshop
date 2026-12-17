// Included by the lease crate's program tests. Exercise the actual generated
// functions with fresh callbacks. Reconstruct a source tree from *observed*
// branches and interrupts, independently of Lean's sharing choices.
use std::collections::BTreeSet;
use std::fmt::Write;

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
    ) -> (String, String) {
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
                ((if verdict { "+" } else { "-" }).into(), format!(".{end}"))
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
                let (a, yes) = child(true);
                let (b, no) = child(false);
                (
                    format!("{op}({a},{b})"),
                    format!(".step .{op} ({yes}) ({no})"),
                )
            }
        }
    }

    fn compare(&mut self, role: &str, spec: &str, ns: &str, source: &str, run: Runner) {
        let mut ops = BTreeSet::new();
        let (shape, tree) = self.explore(role, &mut vec![], run, &mut ops);
        assert_eq!(shape, spec, "{role} differs from Lean source");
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

#[test]
fn native_calls_match_lean() {
    let mut audit = Audit::default();
    audit.lean.push_str("import Main\nopen Activity\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n");
    audit.compare("worker", WORKER_SPEC, "Lease", "Lease.worker", run_worker);
    audit.compare("relay", RELAY_SPEC, "Lease", "Lease.relay", |f| {
        relay(|op| {
            assert_eq!(op.name(), WorkerOp::from(op).name());
            f(label(op, op.name()))
        })
    });
    audit.compare(
        "deliver",
        DELIVER_SPEC,
        "Delivery",
        "Delivery.deliver",
        |f| deliver(|op| f(label(op, op.name()))),
    );
    audit.compare(
        "observer",
        OBSERVER_SPEC,
        "Lease",
        "Projection.observer",
        |f| observer(|op| f(label(op, op.name()))),
    );
    audit.capacity();
    eprintln!(
        "Rust visited {} terminal traces and {} interrupted dispatches.",
        audit.paths.lines().count(),
        audit.cuts
    );
    if let Some(dir) = option_env!("DWW_ACTIVITY_CHECK_DIR") {
        let root = std::path::Path::new(dir);
        std::fs::write(root.join("Artifact.lean"), audit.lean).unwrap();
        std::fs::write(root.join("rust.paths"), audit.paths).unwrap();
    }
}
