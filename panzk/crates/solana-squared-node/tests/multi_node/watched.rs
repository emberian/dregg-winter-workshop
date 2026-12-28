// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared watch` beside a network that somebody breaks: it says what is broken, and fails. Every other test here has the same watcher over its network, and there it has to find nothing.

use std::process::{Child, Command, Stdio};

use super::follow::{Front, Lie};
use super::*;

/// The command, killed when this is dropped, and what it says.
struct Watching {
    process: Child,
    dir: tempfile::TempDir,
}

impl Drop for Watching {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
        if std::thread::panicking() {
            eprintln!("--- the watcher\n{}", self.said());
        }
    }
}

impl Watching {
    /// Over the nodes of `n` that its manifest does not name, and `more`.
    fn over(n: &Net, more: &[&str]) -> Watching {
        let dir = tempfile::tempdir().unwrap();
        let at = |f: &str| dir.path().join(f).to_string_lossy().into_owned();
        let provers = n.of.processes.iter().filter(|p| p.name.starts_with("prover-")).flat_map(|p| ["--node".to_string(), format!("{}={}", p.name, p.url)]);
        let log = std::fs::File::create(at("log")).unwrap();
        let process = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args(["watch", "--manifest", &n.file("network.toml"), "--every-ms", "200", "--control", &at("told"), "--report", &at("report")])
            .args(provers)
            .args(more)
            .stdout(log.try_clone().unwrap())
            .stderr(Stdio::from(log))
            .spawn()
            .unwrap();
        Watching { process, dir }
    }

    fn said(&self) -> String {
        std::fs::read_to_string(self.dir.path().join("log")).unwrap_or_default()
    }

    fn tell(&self, line: &str) {
        let mut f = std::fs::OpenOptions::new().create(true).append(true).open(self.dir.path().join("told")).unwrap();
        writeln!(f, "{line}").unwrap();
        until("the watcher to hear it", || (line == "stop" || self.said().contains(&format!("told: {line}"))).then_some(()));
    }

    /// Wait for its end: whether it found nothing, and its report.
    #[track_caller]
    fn ends(&mut self) -> (bool, Value) {
        let well = until("the watcher to end", || self.process.try_wait().unwrap()).success();
        let r: Value = serde_json::from_slice(&std::fs::read(self.dir.path().join("report")).unwrap()).unwrap();
        assert_eq!(r["holds"], well, "{r}");
        (well, r)
    }
}

fn statements(r: &Value) -> std::collections::BTreeSet<&str> {
    r["broken"].as_array().unwrap().iter().map(|b| text(&b["statement"])).collect()
}

/// A front changes one digit of the header of a batch long settled, and the watcher ends with both headers. Then the provers go while a deposit waits. One watcher is told and owes nobody anything for it; one is
/// not told, and says that they are silent, that L1 stands, and which entry was to be taken in by when; it tells a person that they do not answer, and that all is whole when they are back.
#[test]
fn a_watcher_says_what_is_broken() {
    let n = Net::with(|o| o.pool = false);
    let alice = user(60);
    n.open_account(&alice);
    n.deposit(&addr(&alice), 1_000_000);
    n.deposit(&addr(&alice), 2_000_000);

    let front = Front::of(&n.gateway);
    let named = format!("follower-0={}", front.url);
    let mut w = Watching::over(&n, &["--node", &named]);
    until("the watcher to begin", || w.said().contains("watching").then_some(()));
    std::thread::sleep(Duration::from_secs(4));
    assert!(w.process.try_wait().unwrap().is_none(), "nothing is wrong yet: {}", w.said());
    front.lies(Some((1, Lie::Header)));
    let (well, r) = w.ends();
    assert!(!well && statements(&r).into_iter().eq(["one history"]), "{r}");
    let said = text(&r["broken"][0]["said"]);
    assert!(said.contains("batch 1 ") && said.contains("follower-0"), "{said}");
    println!("  {said}");

    let person = tempfile::tempdir().unwrap();
    let heard = person.path().join("heard");
    let hears = |what: &str| until(&format!("a person to hear {what:?}"), || std::fs::read_to_string(&heard).ok().filter(|t| t.contains(what)));
    let (mut told, mut not_told) = (Watching::over(&n, &[]), Watching::over(&n, &["--go-on", "--tell", &format!("cat >> {}", heard.display())]));
    [&told, &not_told].iter().for_each(|w| until("the watcher to begin", || w.said().contains("watching").then_some(())));
    std::thread::sleep(Duration::from_secs(2));
    for p in ["prover-0", "prover-1"] {
        told.tell(&format!("down {p}"));
        n.of.kill(p).unwrap();
    }
    n.l1.deposit(3_000_000, &wide(&key_of(&addr(&alice))), None).unwrap();
    // Silence is measured in real time. An entry is late only past its window on L1.
    let alert = hears("is in trouble");
    assert!(alert.contains("prover-0 does not answer.") && alert.contains("batch "), "{alert}");
    let queue = n.see();
    let [entry] = &queue.pending_deposits[..] else { panic!("one deposit must be waiting") };
    let due = entry.since + queue.window;
    assert!(queue.slot <= due && !not_told.said().contains("every promise is kept: entry"), "early at slot {}, due by {due}", queue.slot);
    let now = n.l1.warp_slots_rpc(due - queue.slot + 1).unwrap();
    assert_eq!(queue.asks(now), entry.index + 1);
    until("the watcher to say that a promise is not kept", || not_told.said().contains("every promise is kept: entry").then_some(()));
    ["prover-0", "prover-1"].iter().for_each(|p| n.of.start(p).unwrap());
    ["up prover-0", "up prover-1"].iter().for_each(|l| told.tell(l));
    n.still();
    println!("{}", hears("is whole again"));
    [&told, &not_told].iter().for_each(|w| w.tell("stop"));
    let (well, r) = not_told.ends();
    assert!(!well && statements(&r).into_iter().eq(["a node that says it is ready is", "every promise is kept", "it goes on"]), "{r}");
    let late = r["broken"].as_array().unwrap().iter().find(|b| b["statement"] == "every promise is kept").unwrap();
    let said = text(&late["said"]);
    assert!(said.contains(&format!("entry {} ", entry.index)) && said.contains(&format!("by slot {due}.")), "{said}");
    println!("  {said}");
    let (well, r) = told.ends();
    assert!(well, "{r}");
    assert_eq!(r["seen"]["entries"], 1, "the informed watcher saw the same deposit: {r}");
    assert_eq!(n.shown(&key_of(&addr(&alice))).lamports, 6_000_000);
}

/// A member dies and the test says nothing of it: all that the test asked for came, and it fails.
#[test]
#[should_panic(expected = "committee-1 has not answered")]
fn a_test_fails_by_what_its_watcher_saw() {
    let n = Net::with(|o| o.pool = false);
    n.of.of.kill("committee-1").unwrap();
    n.open_account(&user(60));
    let of = n.of.watcher.as_ref().unwrap();
    until("the watcher to miss it", || (!of.broken().is_empty()).then_some(()));
}
