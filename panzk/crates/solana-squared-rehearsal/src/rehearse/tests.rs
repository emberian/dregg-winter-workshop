// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::config::NetworkManifest;

const PLAN: &str = r#"
name = "two"
hours = 1
base_port = 26000

[solana]
machine = "a"
tools = "/opt/agave/bin"
verifier = "verifier.so"

[[machine]]
name = "a"
ssh = "me@a"
addr = "100.64.0.1"
dir = "/srv/lanes/x/"
under = "env SWARM_MEM_MAX={gb}G swarm-build"
threads = 4
runs = ["sequencer", "committee-0..1", "prover-0", "front", "faucet"]

[[machine]]
name = "b"
ssh = "you@b"
addr = "100.64.0.2"
dir = "/srv/lanes/x"
runs = ["committee-2..3", "watchtower", "light-client"]
"#;

fn plan(dir: &Path, text: &str) -> Result<Plan, String> {
    let path = dir.join("rehearsal.toml");
    fs::write(&path, text).unwrap();
    Plan::load(&path)
}

#[test]
fn a_plan_says_where_everything_is() {
    let dir = tempfile::tempdir().unwrap();
    let p = plan(dir.path(), PLAN).unwrap();
    assert_eq!(p.machines[0].runs, ["sequencer", "committee-0", "committee-1", "prover-0", "front", "faucet"]);
    assert_eq!((p.on("committee-3").unwrap().name.as_str(), p.of("committee-"), p.of("prover-")), ("b", 4, 1));
    assert_eq!(p.root(&p.machines[0]), "/srv/lanes/x/two");
    assert_eq!(p.solana_url().unwrap(), "http://100.64.0.1:26203");
    assert_eq!(p.processes().under("a", 12), "env SWARM_MEM_MAX=12G swarm-build");
    assert_eq!(p.processes().under("b", 12), "");
    assert!(p.out().ends_with("two") && p.solana.verifier.is_absolute());
    for (from, to, why) in [
        ("committee-2..3", "committee-1..3", "committee-1 runs twice"),
        ("committee-2..3", "committee-3..2", "a range is written"),
        ("\"you@b\"", "\"you@b; true\"", "ssh"),
        ("\"you@b\"", "\"-oProxyCommand=x@b\"", "ssh"),
        ("dir = \"/srv/lanes/x\"", "dir = \"/\"", "dir"),
        ("dir = \"/srv/lanes/x\"", "dir = \"/srv/../x\"", "absolute directory"),
        ("name = \"two\"", "name = \"..\"", "begins with a dot"),
        ("machine = \"a\"", "machine = \"c\"", "no machine \"c\""),
        ("\"prover-0\", ", "", "nobody proves"),
        ("hours = 1", "hours = 1\nproducers = [3, 2]", "of kind samasika"),
        ("hours = 1", "hours = 0", "hours"),
        ("hours = 1", "hours = 1\nsettled_by = \"committee\"", "unknown variant"),
        ("hours = 1", "hours = 1\nfront_limits = { actions_of_all = 6 }", "front_limits"),
        ("tools = \"/opt/agave/bin\"\n", "", "runs on this machine"),
    ] {
        assert!(PLAN.contains(from));
        let e = plan(dir.path(), &PLAN.replacen(from, to, 1)).unwrap_err();
        assert!(e.contains(why), "{to}: {e}");
    }
}

/// `keygen`'s network is all on one machine. Afterwards every node is where the plan has it, others are told that address, and its host starts it as a process that ends by itself.
#[test]
fn a_network_is_spread_over_the_machines_of_its_plan() {
    let dir = tempfile::tempdir().unwrap();
    let p = plan(dir.path(), &PLAN.replace("hours = 1", "hours = 3\nsettled_by = \"proof\"\ngather_ms = 700")).unwrap();
    let o = KeygenOptions { max_seqs: 2, first_epoch: None, max_rounds: 1, tickets: 0, ..p.keygen(&p.out().join("net"), &Programs { vault: [1; 32], verifier: [2; 32] }).unwrap() };
    let made = generate_cluster_configs(&o).unwrap();
    let c = cluster(&p, &made.cluster).unwrap();
    let out = p.out().join("rollout");
    emit_deployment(&c, &out, Start::Processes(&p.processes())).unwrap();
    let m = NetworkManifest::load(out.join("network.toml")).unwrap();
    assert_eq!((m.sequencer_url.as_str(), m.light_client_url.as_str(), m.l1_rpc_url.as_str()), ("http://100.64.0.1:26001", "http://100.64.0.2:26002", "http://100.64.0.1:26203"));
    assert_eq!(m.members.iter().map(|m| m.endpoint.as_str()).collect::<Vec<_>>(), ["http://100.64.0.1:26010", "http://100.64.0.1:26011", "http://100.64.0.2:26012", "http://100.64.0.2:26013"]);
    assert!(!toml::to_string(&m).unwrap().contains("127.0.0.1"), "somebody is told of an address that is only this machine's");
    let s = RoleConfig::load(out.join("configs/sequencer.toml")).unwrap();
    assert_eq!((s.bind_addr.as_str(), s.threads, s.gather_ms), ("100.64.0.1:26001", Some(4), 700));
    assert!(s.purse.is_some(), "Solana is not this machine's own");
    let run = fs::read_to_string(out.join("units/prover-0.run")).unwrap();
    assert!(run.contains("timeout -k 30 3h env SWARM_MEM_MAX=12G swarm-build /srv/lanes/x/two/prover-0/bin/") && !run.contains('@'), "{run}");
    let rollout = fs::read_to_string(out.join("rollout.sh")).unwrap();
    assert!(!rollout.contains("systemctl") && !rollout.contains("journalctl") && rollout.contains("'you@b'"), "{rollout}");
    for f in ["rollout.sh", "units/sequencer.run", "units/committee-3.run"] {
        assert!(Command::new("bash").arg("-n").arg(out.join(f)).status().unwrap().success(), "{f}");
    }
    // A node that the plan forgot, and one that the network has not.
    let e = cluster(&plan(dir.path(), &PLAN.replace("\"watchtower\"", "\"watchman\"")).unwrap(), &made.cluster).unwrap_err();
    assert!(e.contains("No machine runs [watchtower]") && e.contains("no [watchman]"), "{e}");
}

/// What the file of the milliseconds says holds from the next request on, on a connection that is open too.
#[test]
fn a_request_to_a_solana_far_away_takes_longer() {
    let dir = tempfile::tempdir().unwrap();
    let ms = dir.path().join("ms");
    let of = || TcpListener::bind("127.0.0.1:0").unwrap();
    use std::io::Read as _;
    use std::net::{TcpListener, TcpStream};
    let (solana, near) = (of(), of());
    let (at, to) = (near.local_addr().unwrap(), solana.local_addr().unwrap().to_string());
    std::thread::spawn(move || {
        for mut s in solana.incoming().flatten() {
            std::thread::spawn(move || {
                let mut b = [0; 4];
                while s.read_exact(&mut b).is_ok() {
                    s.write_all(&b).unwrap();
                }
            });
        }
    });
    let file = ms.clone();
    std::thread::spawn(move || far::serve(&near, &to, &file));
    let mut s = TcpStream::connect(at).unwrap();
    let mut ask = || {
        let (t, mut b) = (Instant::now(), [0; 4]);
        s.write_all(b"ping").and_then(|()| s.read_exact(&mut b)).map(|()| t.elapsed())
    };
    ask().unwrap();
    fs::write(&ms, "300\n").unwrap();
    assert!((0..2).all(|_| ask().unwrap() >= Duration::from_millis(300)));
    fs::write(&ms, "cut\n").unwrap();
    assert!(ask().is_err());
}

#[cfg(target_os = "linux")]
mod on_linux {
    use super::*;

    /// A process on one processor is said to be starved, by what this machine says of it, and one that is free is not.
    #[test]
    fn a_process_on_one_processor_is_starved() {
        let cores = std::thread::available_parallelism().unwrap().get();
        let dir = tempfile::tempdir().unwrap();
        let first = processors().split([',', '-']).next().unwrap().to_string();
        let mut all: Vec<_> = [("free", vec!["sleep", "60"]), ("pinned", vec!["taskset", "-c", first.as_str(), "sleep", "60"])].into_iter().map(|(n, args)| {
            fs::create_dir(dir.path().join(n)).unwrap();
            let c = Command::new("setsid").args(args).spawn().unwrap();
            fs::write(dir.path().join(n).join("pid"), format!("{}\n", c.id())).unwrap();
            c
        }).collect();
        std::thread::sleep(Duration::from_millis(300));
        let said = bash(&on_processors(&dir.path().to_string_lossy()));
        all.iter_mut().for_each(|c| {
            c.kill().unwrap();
            c.wait().unwrap();
        });
        assert!(said.0 && said.1.contains("free ") && said.1.contains("pinned "), "{said:?}");
        let few = starved(&said.1, cores);
        assert_eq!(few, if cores > 1 { vec![format!("pinned has 1 of {cores} processors ({first})")] } else { vec![] }, "{said:?}");
    }

    /// A thread that is pinned is seen to be, by itself and by what it starts, and that is what `up` looks for after the keys.
    #[test]
    fn who_is_pinned_is_seen_to_be() {
        let theirs = || {
            let o = Command::new("sh").args(["-c", "grep Cpus_allowed_list: /proc/self/status | cut -f2"]).output().unwrap();
            String::from_utf8(o.stdout).unwrap().trim().to_string()
        };
        let all = processors();
        assert!(!all.is_empty());
        assert_eq!(theirs(), all);
        let first: usize = all.split([',', '-']).next().unwrap().parse().unwrap();
        let (own, started) = std::thread::spawn(move || {
            // SAFETY: a set is plain data, and the processor is one of this process's own.
            unsafe {
                let mut set: libc::cpu_set_t = std::mem::zeroed();
                libc::CPU_SET(first, &mut set);
                assert_eq!(libc::sched_setaffinity(0, size_of::<libc::cpu_set_t>(), &set), 0);
            }
            (processors(), theirs())
        }).join().unwrap();
        assert_eq!((own, started), (first.to_string(), first.to_string()));
        assert_eq!(processors(), all);
    }

    /// What a process and those that it started have is what this machine says of them, and one that is down has no line.
    #[test]
    fn the_memory_of_a_process_is_its_groups() {
        let dir = tempfile::tempdir().unwrap();
        let names = ["a".to_string(), "b".to_string()];
        names.iter().for_each(|n| fs::create_dir(dir.path().join(n)).unwrap());
        let mut c = Command::new("setsid").args(["bash", "-c", "x=$(head -c 60000000 /dev/zero | tr '\\0' x); echo there; sleep 60; echo gone"]).stdout(Stdio::piped()).spawn().unwrap();
        use std::io::BufRead as _;
        let mut line = String::new();
        std::io::BufReader::new(c.stdout.take().unwrap()).read_line(&mut line).unwrap();
        fs::write(dir.path().join("a/pid"), format!("{}\n", c.id())).unwrap();
        let said = bash(&run::memory::asked(&dir.path().to_string_lossy(), &names.iter().collect::<Vec<_>>()));
        assert!(Command::new("kill").args(["-KILL", "--", &format!("-{}", c.id())]).status().unwrap().success());
        c.wait().unwrap();
        let mb = run::memory::read(&said.1);
        // It has 57 MB and a shell's own two. The kernel counts per processor and adds up late, so it may say a megabyte less.
        assert!(said.0 && mb.len() == 1 && (50..400).contains(&mb["a"]), "{said:?}");
    }

    /// The node is killed that says it, by the line that says it, and one that said it before is not.
    #[test]
    fn who_is_in_the_middle_of_a_batch_is_killed() {
        use amid::Part;
        let dir = tempfile::tempdir().unwrap();
        let nodes = ["committee-0", "committee-1"].map(String::from);
        for n in &nodes {
            let d = dir.path().join(n);
            fs::create_dir(&d).unwrap();
            fs::write(d.join("log"), Part::Vote.line(3, "\n")).unwrap();
            fs::write(d.join("run"), "#!/usr/bin/env bash\necho \"$1\" > \"$(dirname \"$0\")/told\"\n").unwrap();
            assert!(Command::new("chmod").arg("+x").arg(d.join("run")).status().unwrap().success());
        }
        assert_eq!(amid::kill(dir.path(), &nodes, Part::Vote, Duration::from_millis(50)), Ok(None));
        let log = dir.path().join("committee-1/log");
        let says = std::thread::spawn(move || {
            let mut f = fs::OpenOptions::new().append(true).open(log).unwrap();
            // Another part, half a line, and its end.
            for some in [Part::Proof.line(4, "\n"), "[committee] ".into(), Part::Vote.line(41, ", round 0"), ": Precommit\n".into()] {
                std::thread::sleep(Duration::from_millis(30));
                f.write_all(some.as_bytes()).unwrap();
            }
        });
        let (who, line) = amid::kill(dir.path(), &nodes, Part::Vote, Duration::from_secs(20)).unwrap().unwrap();
        says.join().unwrap();
        assert_eq!((who.as_str(), Part::Vote.batch(&line), Part::Proof.batch(&line)), ("committee-1", Some(41), None));
        assert!(fs::read_to_string(dir.path().join("committee-1/told")).unwrap() == "kill\n" && !dir.path().join("committee-0/told").exists());
    }

    fn bash(script: &str) -> (bool, String) {
        let mut c = Command::new("bash").arg("-s").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::piped()).spawn().unwrap();
        c.stdin.take().unwrap().write_all(read_whole(script).as_bytes()).unwrap();
        let o = c.wait_with_output().unwrap();
        (o.status.success(), format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)).trim().into())
    }

    struct Host {
        _dir: tempfile::TempDir,
        p: Plan,
        root: String,
    }

    impl Host {
        fn new() -> Self {
            let dir = tempfile::tempdir().unwrap();
            let at = dir.path().to_str().unwrap();
            let p = plan(dir.path(), &PLAN.replace("dir = \"/srv/lanes/x/\"", &format!("dir = \"{at}/host\""))).unwrap();
            let root = p.root(&p.machines[0]);
            fs::create_dir_all(&root).unwrap();
            fs::write(format!("{root}/{MARK}"), "two\n").unwrap();
            Host { _dir: dir, p, root }
        }

        /// A process with a child of its own, both of which do not mind being asked to end if `deaf`.
        fn start(&self, name: &str, deaf: bool) -> i32 {
            let dir = format!("{}/{name}", self.root);
            fs::create_dir_all(&dir).unwrap();
            let program = format!("{dir}/program");
            fs::write(&program, format!("#!/usr/bin/env bash\n{}\nsleep 300 & while :; do sleep 0.1; done\n", if deaf { "trap '' TERM" } else { "" })).unwrap();
            let run = format!("{dir}/run");
            fs::write(&run, Control { dir: &dir, hours: 1, under: String::new(), env: vec!["A=b".into()], command: format!("bash {program}") }.script()).unwrap();
            assert_eq!(bash(&format!("chmod 700 '{run}'; '{run}' start; '{run}' start")), (true, String::new()));
            let pid = fs::read_to_string(format!("{dir}/pid")).unwrap().trim().parse().unwrap();
            assert_eq!(self.run(name, "state"), "runs");
            pid
        }

        fn run(&self, name: &str, what: &str) -> String {
            let (ok, said) = bash(&format!("'{}/{name}/run' {what}", self.root));
            assert!(ok, "{said}");
            said
        }
    }

    /// Whether anybody is left in the group.
    fn there(group: i32) -> bool {
        // SAFETY: a plain system call that sends nothing.
        unsafe { libc::kill(-group, 0) == 0 }
    }

    #[test]
    fn a_process_ends_with_its_children() {
        let h = Host::new();
        let a = h.start("a", false);
        assert_eq!(h.run("a", "pause"), "");
        assert_eq!(h.run("a", "stop"), "", "one that is paused too");
        assert!(!there(a) && h.run("a", "state") == "down" && h.run("a", "stop").is_empty());
        let b = h.start("a", false);
        h.run("a", "kill");
        assert!(!there(b));
        // The number is somebody else's by now.
        let mut other = Command::new("sleep").arg("300").spawn().unwrap();
        fs::write(format!("{}/a/pid", h.root), other.id().to_string()).unwrap();
        assert_eq!(h.run("a", "stop"), "");
        assert!(other.try_wait().unwrap().is_none());
        other.kill().unwrap();
        other.wait().unwrap();
    }

    /// What is there after an `up` that failed anywhere: a process that runs, one that ended, a directory in which nothing was started, and one that runs and whose number was lost.
    #[test]
    fn a_machine_has_nothing_left_or_is_said_to() {
        let h = Host::new();
        let m = &h.p.machines[0];
        let ends = || bash(&(found(&h.p, m) + "bad=0; for r in \"$d\"/*/run; do [ ! -x \"$r\" ] || \"$r\" stop || bad=1; done; return $bad"));
        let removes = || bash(&removal(&h.p, m));
        let (a, b, lost) = (h.start("a", false), h.start("b", false), h.start("lost", false));
        h.run("b", "kill");
        fs::create_dir_all(format!("{}/empty", h.root)).unwrap();
        fs::remove_file(format!("{}/lost/pid", h.root)).unwrap();
        assert!(ends().0 && !there(a) && !there(b) && there(lost));
        let (ok, said) = removes();
        assert!(!ok && said.contains(&format!("{lost} ")) && said.contains("nothing was removed") && Path::new(&h.root).exists(), "{said}");
        // SAFETY: a plain system call, of a group that this test made.
        unsafe { libc::kill(-lost, libc::SIGKILL) };
        until("its end", Duration::from_secs(10), || if there(lost) { Err(String::new()) } else { Ok(()) }).unwrap();
        assert_eq!(removes(), (true, String::new()));
        assert!(!Path::new(&h.root).exists() && ends().0 && removes().0, "and again");
        // Another's directory of the same name.
        fs::create_dir_all(&h.root).unwrap();
        assert!(!ends().0 && !removes().0 && Path::new(&h.root).exists());
    }
}

/// The same seed breaks the same things, another others, and nobody who has signed is made to forget it.
#[test]
fn faults_are_those_of_their_seed() {
    use run::{Fault, faults};
    let dir = tempfile::tempdir().unwrap();
    let p = plan(dir.path(), &PLAN.replace("\"light-client\"]", "\"light-client\", \"follower-0\", \"outside-prover-0\"]")).unwrap();
    let all: Vec<_> = (0..40).flat_map(|seed| faults(&p, seed, 30)).map(|f| f.1).collect();
    assert_eq!(faults(&p, 7, 30), faults(&p, 7, 30));
    assert_ne!(faults(&p, 7, 30), faults(&p, 8, 30));
    let (mut kinds, mut blank) = (BTreeSet::new(), BTreeSet::new());
    for f in &all {
        kinds.insert(serde_json::to_value(f).unwrap().as_object().unwrap().keys().next().unwrap().clone());
        match f {
            Fault::Blank { node } => assert!(blank.insert(node.as_str()) || !blank.is_empty()),
            // Solana and the front are on the other.
            Fault::Cut { machine, .. } => assert_eq!(machine, "b"),
            Fault::Away { node, .. } | Fault::Behind { node, .. } => assert!(node != "front" && node != "faucet" && !node.starts_with("outside")),
            Fault::Far { ms, .. } => assert!((100..=600).contains(ms)),
            Fault::Amid { .. } => panic!("a seed deals none"),
        }
    }
    // Every seed has each kind when there is time for it, and a member that is away for longer than the others keep.
    for seed in 0..40 {
        let all = faults(&p, seed, 40);
        assert!(all.iter().any(|f| matches!(f.1, Fault::Cut { .. })), "{seed}");
        assert!(all.iter().any(|f| matches!(&f.1, Fault::Behind { node, batches } if node.starts_with("committee-") && *batches > crate::core::KEPT as u64)), "{seed}");
    }
    assert_eq!((kinds.len(), blank), (5, BTreeSet::from(["follower-0", "light-client", "watchtower"])));
}

/// A machine without `ssh` is this one. What the script does to it, it does without `ssh`; what is another's still goes there.
#[test]
fn a_plan_may_be_of_this_machine_alone() {
    let dir = tempfile::tempdir().unwrap();
    let own = PLAN.replace("ssh = \"me@a\"\n", "").replace("tools = \"/opt/agave/bin\"", "vault = \"vault.so\"");
    let p = plan(dir.path(), &own).unwrap();
    assert!(p.machines[0].is_here() && !p.machines[1].is_here());
    assert_eq!(p.machines[0].sh("echo here").unwrap(), "here");
    assert_eq!(p.processes().under("here", 12), "env SWARM_MEM_MAX=12G swarm-build");
    fs::write(dir.path().join("a file"), "of it").unwrap();
    let to = dir.path().join("to").to_string_lossy().into_owned();
    p.machines[0].put(&[&dir.path().join("a file")], &to).unwrap();
    assert_eq!(fs::read_to_string(format!("{to}/a file")).unwrap(), "of it");
}

/// The rehearsal that is a gate breaks something of every kind that has room in its minutes, and it is the node that people ask which begins again with nothing. A change of [`run::faults`] or of its plan asks for another seed there.
#[test]
fn the_gate_has_its_faults() {
    use run::{Fault, faults};
    let test = include_str!("../../../solana-squared-node/tests/multi_node/rehearsal.rs");
    let of = |name: &str| test.split_once(&format!("const {name}: &str = \"")).and_then(|s| s.1.split_once('"')).unwrap().0.parse::<u64>().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let text = include_str!("../../../solana-squared-node/tests/multi_node/rehearsal.toml").replace("BASE_PORT", "10000").replace("DIR", "/srv");
    let p = plan(dir.path(), &text).unwrap();
    let every = |seed| {
        let all = faults(&p, seed, of("MINUTES"));
        let has = |f: &dyn Fn(&Fault) -> bool| all.iter().any(|x| f(&x.1));
        let long = |f: &Fault| matches!(f, Fault::Behind { batches, .. } if *batches > crate::core::KEPT as u64);
        !has(&long)
            && has(&|f| matches!(f, Fault::Cut { .. }))
            && has(&|f| matches!(f, Fault::Far { .. }))
            && has(&|f| matches!(f, Fault::Blank { node } if node == "light-client"))
            && has(&|f| matches!(f, Fault::Behind { .. }))
            && has(&|f| matches!(f, Fault::Away { node, .. } if node == "sequencer"))
            && has(&|f| matches!(f, Fault::Away { node, .. } if node.starts_with("committee-")))
    };
    assert!(every(of("SEED")), "{:?}: the first seeds that have them are {:?}", faults(&p, of("SEED"), of("MINUTES")), (0..200_000).filter(|s| every(*s)).take(5).collect::<Vec<_>>());
}

/// A person who was let through without a step has not gone the whole way, though the journey ended well.
#[test]
fn a_completed_journey_need_not_have_two_payouts() {
    let reports = ["both_paid", "buyer_paid", "seller_paid", "neither_paid", "buyer_paid"]
        .map(|outcome| serde_json::json!({ "left_out": [], "flow_outcome": outcome }));
    let mut all = reports.to_vec();
    all.push(serde_json::json!({ "left_out": [], "flow_cleared_seq": 99 }));
    assert_eq!(run::flow_outcomes(&all), serde_json::json!({
        "both_paid": 1, "buyer_paid": 2, "seller_paid": 1, "neither_paid": 1, "unreported": 1,
    }));
}

#[test]
fn a_step_that_was_left_out_is_said() {
    let end = |out: &str| format!("    3s alice has an account\n{{\"left_out\":{out},\"envelope_seq\":12}}\n");
    assert_eq!(run::did(&end("[]"), true).unwrap()["envelope_seq"], 12);
    assert!(run::did(&end("[\"private orders\"]"), true).unwrap_err().contains("private orders"));
    assert!(run::did(&end("[\"private orders\"]"), false).is_ok());
    assert!(run::did(&end("[\"envelope\",\"private orders\"]"), false).unwrap_err().contains("envelope"));
    assert!(run::did("L1 paid bob\n", true).is_err());
}

/// The faults of a seed are those it had, and a node is killed amid each part of a batch beside them, though the seed has fewer faults than there are parts.
#[test]
fn a_node_is_killed_amid_each_part_of_a_batch() {
    use run::{Fault, faults};
    let dir = tempfile::tempdir().unwrap();
    let p = plan(dir.path(), PLAN).unwrap();
    for minutes in [1, 40] {
        let all = faults(&p, 6, minutes);
        let mixed = run::with_amid(all.clone(), 6);
        let (amid, others): (Vec<_>, Vec<_>) = mixed.into_iter().partition(|(_, f)| matches!(f, Fault::Amid { .. }));
        assert_eq!((others, amid.len()), (all, 3));
    }
}

/// The alarms are read as every script of a rehearsal is run, where one command that fails ends it: also on a machine where nobody makes batches, and from a log without one.
#[test]
fn alarms_are_read_where_nobody_makes_batches_too() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path().to_string_lossy().to_string();
    let read = || {
        let o = Command::new("bash").args(["-c", &read_whole(&run::alarms(&root))]).output().unwrap();
        assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
        String::from_utf8(o.stdout).unwrap()
    };
    assert_eq!(read(), "");
    fs::create_dir(dir.path().join("sequencer")).unwrap();
    fs::write(dir.path().join("sequencer/log"), "batch 3 settled\n").unwrap();
    assert_eq!(read(), "");
    fs::create_dir(dir.path().join("producer-2")).unwrap();
    let alarm = "[sequencer] ALARM committee_double_vote: member 4 voted for two batches at 7, round 90\n";
    fs::write(dir.path().join("producer-2/log"), format!("{alarm}{alarm}batch 4 settled\n")).unwrap();
    assert_eq!(read(), alarm);
    // `grep` has no 1 for a failure to read: here the script is given one that fails so.
    let fails = run::alarms(&root).replace("grep -a", "grep -a --no-such-option");
    assert!(!Command::new("bash").args(["-c", &read_whole(&fails)]).output().unwrap().status.success());
}

/// All threads of a process count together, and one that has ended says nothing.
#[test]
fn processors_are_counted_over_the_threads() {
    let said = "prover-0 0,24 1 2 3 \nsequencer 0,1 \nproducer-1 0-47 \nfront \n";
    assert_eq!(starved(said, 4), ["sequencer has 2 of 4 processors (0,1)"]);
    assert_eq!(starved(said, 6).len(), 2);
}

/// Who voted twice or gave what is wrong is read from the logs of those who make batches as they say it, and from no other alarm.
#[test]
fn who_lies_is_named_by_the_logs() {
    let said = "[sequencer] ALARM committee_double_vote: member 4 voted for two batches at 7, round 90\n\
                [sequencer] ALARM committee_double_vote: member 1 voted for two batches at 8, round 95\n\
                [sequencer] ALARM committee_bad_release: member 2 signed for batch 9 what its lock does not ask of it (not a release): 00\n\
                [sequencer] ALARM committee_bad_opening: what member 3 gave for batch 9 opens nothing: no share\n\
                [sequencer] ALARM producer: batch 9 is not made: member 0\n";
    assert_eq!(run::named(said, &["committee_double_vote"]), [1, 4].into());
    assert_eq!(run::named(said, &["committee_bad_release", "committee_bad_opening"]), [2, 3].into());
}

/// A plan with a liar in a place where it cannot lie, or with more of them than the protocol bears, would say of the network what is not so.
#[test]
fn liars_are_as_many_as_the_protocol_bears() {
    let dir = tempfile::tempdir().unwrap();
    let with = |nodes: &str| plan(dir.path(), &PLAN.replace("[solana]", &format!("[liars]\nprogram = \"liar\"\nnodes = {{ {nodes} }}\n\n[solana]")));
    let l = with("committee-3 = \"silent\", sequencer = \"two-statements\"").unwrap().liars.unwrap();
    assert!(l.program.is_absolute() && l.nodes.len() == 2);
    for (nodes, why) in [
        ("committee-2 = \"silent\", committee-3 = \"bends\"", "more than the protocol bears"),
        ("committee-3 = \"two-statements\"", "a producer's"),
        ("sequencer = \"two-votes\"", "a member's"),
        ("sequencer = \"silent\"", "a member's"),
        ("committee-9 = \"silent\"", "runs on a machine"),
        ("committee-3 = \"votes\"", "votes"),
    ] {
        let e = with(nodes).unwrap_err();
        assert!(e.contains(why), "{nodes}: {e}");
    }
}

/// The stake of whoever signed twice is gone and every other is what it was. One that is still there, and one of the honest that is gone or less, are each said.
#[test]
fn who_signed_twice_has_lost_its_stake_and_nobody_else() {
    let of = |s: &[(u8, u64)]| s.iter().map(|(k, n)| ([*k; 32], *n)).collect::<BTreeMap<_, _>>();
    let (began, twice) = (of(&[(1, 30), (2, 25), (3, 10)]), BTreeSet::from([[3; 32]]));
    let says = |now: &[(u8, u64)]| run::lost(began.clone(), &of(now), &twice);
    assert_eq!(says(&[(1, 30), (2, 25)]), Ok(vec![10]));
    for now in [&[(1, 30), (2, 25), (3, 10)][..], &[(1, 30)], &[(1, 30), (2, 24)]] {
        assert!(says(now).unwrap_err().contains("of the honest"), "{now:?}");
    }
    assert!(run::lost(of(&[(1, 30)]), &of(&[(1, 30)]), &twice).is_err());
}

/// What makes a node lie is in no build but one that says so.
#[test]
fn a_build_says_whether_its_nodes_can_lie() {
    assert_eq!(crate::BUILD == crate::LIAR, cfg!(feature = "liars"));
}

/// A network whose lease is longer than an epoch, which a turn needs, has a vault that opens: its stakes are bound for less than one. With a short lease they are bound as long as it.
#[test]
fn a_lease_may_be_longer_than_an_epoch() {
    let dir = tempfile::tempdir().unwrap();
    let options = |more: &str| {
        let many = PLAN.replace("[solana]", &format!("kind = \"samasika\"\nproducers = [30, 25, 25, 20]\nslot_len = 2\n{more}\n[solana]")).replace("\"watchtower\"", "\"producer-1..3\", \"watchtower\"");
        let p = plan(dir.path(), &many).unwrap();
        p.keygen(&dir.path().join("net"), &Programs { vault: [1; 32], verifier: [2; 32] }).unwrap()
    };
    let epoch = 2 * dsig_solana_wire::samasika::EPOCH_SLOTS;
    let long = options("lease_slots = 5000000");
    assert!(long.lease_slots > epoch && long.unbond_slots == epoch - 1);
    let short = options("lease_slots = 9000");
    assert_eq!((short.lease_slots, short.unbond_slots), (9_000, 9_000));
}

/// Producers of a rehearsal make batches on demand, as those of `keygen --producers` do, and by the lottery alone only where the plan says so.
#[test]
fn a_rehearsal_has_the_clock_of_a_new_network() {
    let dir = tempfile::tempdir().unwrap();
    let two_gear = |text: &str| {
        let p = plan(dir.path(), text).unwrap();
        p.keygen(&dir.path().join("net"), &Programs { vault: [1; 32], verifier: [2; 32] }).unwrap().two_gear
    };
    let many = |more: &str| {
        PLAN.replace("[solana]", &format!("kind = \"samasika\"\nproducers = [30, 25, 25, 20]\n{more}\n[solana]")).replace("\"watchtower\"", "\"producer-1..3\", \"watchtower\"")
    };
    assert!(two_gear(&many("")));
    assert!(!two_gear(&many("lottery_only = true")));
    assert!(!two_gear(PLAN));
}

/// The slot that Solana goes on in is of the next epoch by the ledger's own reckoning, a little after its beginning, wherever in an epoch it was.
#[test]
fn solana_goes_on_after_the_turn() {
    use dsig_solana_wire::samasika::{EPOCH_SLOTS, epoch_of, slot_at};
    for (genesis, len) in [(143, 2), (0, 1), (900_000_001, 5)] {
        for at in [0, 1, EPOCH_SLOTS - 1, EPOCH_SLOTS, 3 * EPOCH_SLOTS + 7] {
            let was = genesis + at * len + len - 1;
            let (epoch, to) = run::turn::next_epoch(genesis, len, was, 3);
            let slot = slot_at(genesis, len, to).unwrap();
            assert!(to > was && epoch == epoch_of(at) + 1 && slot == epoch * EPOCH_SLOTS + 3, "{genesis} {len} {at}");
        }
    }
}

/// A node that has too much is said once, when it comes to it, and what is kept of it is the most that it had and when.
#[test]
fn a_node_that_grows_is_said() {
    use run::memory::{Held, Most, read};
    let now = |said: &str| read(said);
    assert_eq!(now("sequencer 1048576\ncommittee-0 0\nproducer-1 x\n"), BTreeMap::from([("sequencer".to_string(), 1_024)]));
    let mut h = Held::default();
    let mut looks = |mb: u64, batch: u64| h.look(&BTreeMap::from([("sequencer".to_string(), mb)]), Some(batch), Some(3_000)).len();
    assert_eq!([looks(1_000, 3), looks(3_000, 40), looks(3_400, 60), looks(3_500, 64), looks(2_000, 70), looks(3_200, 80)], [0, 0, 1, 0, 0, 0]);
    assert_eq!(h.said()["sequencer"], serde_json::json!(Most { most_mb: 3_500, at_batch: Some(64), last_mb: 3_200 }));
}

/// Five minutes without a batch are too long, counted anew when somebody goes or comes back on purpose, and not when somebody who is behind says less. Each standstill is said once.
#[test]
fn a_network_that_stands_still_is_said_to() {
    let nobody = BTreeSet::new();
    let away = BTreeSet::from(["producer-4".to_string()]);
    assert_eq!([1, 2, 5].map(|slot_len| run::still::most(16 * slot_len).as_secs()), [300, 300, 720]);
    let mut s = run::still::Still::new(run::still::most(32));
    let mut look = |at: u64, settled: Option<u64>, down: &BTreeSet<String>| s.look(Duration::from_secs(at), settled, down).is_some();
    assert_eq!([look(0, Some(7), &nobody), look(300, Some(7), &nobody), look(301, None, &nobody), look(400, Some(6), &nobody)], [false, false, true, false]);
    assert_eq!([look(410, Some(8), &nobody), look(600, Some(8), &away), look(890, Some(8), &nobody), look(1_190, Some(8), &nobody)], [false; 4]);
    assert_eq!([look(1_191, Some(8), &nobody), look(1_192, Some(9), &nobody), look(1_493, Some(9), &nobody)], [true, false, true]);
    let v = s.said();
    assert_eq!((&v["longest"]["seconds"], &v["longest"]["after_batches"], &v["longest"]["down"][0]), (&781.into(), &8.into(), &"producer-4".into()));
    assert_eq!((&v["longest_with_nobody_down"]["seconds"], &v["longest_with_nobody_down"]["after_batches"]), (&400.into(), &7.into()));
}

/// A machine that says that nobody listens is there. One that says nothing is not.
#[test]
fn a_machine_that_refuses_is_there() {
    let here = std::net::IpAddr::from([127, 0, 0, 1]);
    let l = std::net::TcpListener::bind((here, 0)).unwrap();
    let port = l.local_addr().unwrap().port();
    assert!(run::answers(here, port));
    drop(l);
    assert!(run::answers(here, port));
    // An address that is nobody's (RFC 5737).
    assert!(!run::answers(std::net::IpAddr::from([192, 0, 2, 1]), 9));
}

/// The front is told who asks by the door alone: what a visitor writes there itself is taken out.
#[test]
fn a_door_says_whose_it_is() {
    use std::io::Read as _;
    let front = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let to = front.local_addr().unwrap().to_string();
    let heard = std::thread::spawn(move || {
        let (mut s, _) = front.accept().unwrap();
        let (mut all, mut some) = (Vec::new(), [0; 1024]);
        while !all.ends_with(b"body") {
            let n = s.read(&mut some).unwrap();
            all.extend_from_slice(&some[..n]);
        }
        s.write_all(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}").unwrap();
        String::from_utf8(all).unwrap()
    });
    let door = run::door::Door::open(std::net::TcpListener::bind("127.0.0.1:0").unwrap(), &to, std::net::Ipv4Addr::new(10, 1, 2, 3)).unwrap();
    let said = ureq::post(&format!("http://{}/node/submit", door.at)).set("X-Forwarded-For", "8.8.8.8").send_string("body").unwrap().into_string().unwrap();
    let heard = heard.join().unwrap();
    assert!(said == "{}" && heard.starts_with("POST /node/submit HTTP/1.1\r\n"), "{heard}");
    assert!(heard.contains("X-Forwarded-For: 10.1.2.3\r\n") && !heard.contains("8.8.8.8") && heard.ends_with("\r\n\r\nbody"), "{heard}");
}

#[test]
fn custody_programs_use_the_manifest_keys() {
    let dir = tempfile::tempdir().unwrap();
    let text = PLAN.replace("[solana]", "[solana]\ncustody = true");
    let p = plan(dir.path(), &text).unwrap();
    let net = p.out().join("net");
    let keys = p.out().join("solana-keys");
    let o = p.keygen(&net, &Programs { vault: [1; 32], verifier: [2; 32] }).unwrap();
    assert!(o.custody);
    // Test the key files against a manifest with an already named room.
    let execution = L1ExecutionKind::in_room(&format!("{}:{}", crate::cli::ROOM, hex::encode([4u8; 32])));
    let mut m = generate_cluster_configs(&KeygenOptions { execution, max_seqs: 2, first_epoch: None, max_rounds: 1, tickets: 0, pool: false, ..o }).unwrap().manifest;
    let c = m.custody.as_mut().unwrap();
    (c.batch_circuit, c.escape_circuit) = ([1; 32], [1; 32]);
    assert!(program_keys(&m, &net, &keys).unwrap_err().contains("ESCAPE_CIRCUIT"));
    m.custody.as_mut().unwrap().escape_circuit = [2; 32];
    program_keys(&m, &net, &keys).unwrap();
    let c = m.proof_programs().unwrap();
    for (name, id) in ["stake", "trampoline", "last_proof"].into_iter().zip([c.stake, m.trampoline_program_id().unwrap().unwrap(), c.decider]) {
        let bytes: Vec<u8> = serde_json::from_slice(&fs::read(keys.join(format!("{name}.json"))).unwrap()).unwrap();
        assert_eq!(SigningKey::from_keypair_bytes(&bytes.try_into().unwrap()).unwrap().verifying_key().to_bytes(), id);
    }
    m.custody.as_mut().unwrap().stake = [5; 32];
    assert!(program_keys(&m, &net, &keys).unwrap_err().contains("stake.key differs"));
}
