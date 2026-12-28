// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

fn small(dir: PathBuf) -> KeygenOptions {
    KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir) }
}

#[test]
fn only_the_local_directory_proof_can_spend_the_extra_time() {
    let secs = Duration::from_secs;
    let cap = secs(1200);
    assert_eq!(directory_budget(secs(500), None, None, cap), secs(360));
    assert_eq!(directory_budget(secs(500), Some(secs(30)), None, secs(360)), secs(360));
    // A long proof fits. A frozen cursor still expires at the total bound.
    assert!(directory_budget(secs(601), Some(secs(30)), None, cap) >= secs(601));
    assert_eq!(directory_budget(secs(1500), Some(secs(30)), None, cap), cap);
    // A finished proof earns no further extension during replication.
    assert_eq!(directory_budget(secs(1000), Some(secs(30)), Some(secs(600)), cap), secs(930));
    assert_eq!(directory_budget(secs(1000), Some(secs(30)), Some(secs(20)), cap), secs(360));
}

#[test]
fn keygen_makes_a_committee_its_nodes_can_be() {
    let tmp = tempfile::tempdir().unwrap();
    let o = small(tmp.path().join("net"));
    let made = generate_cluster_configs(&o).unwrap();
    let m = NetworkManifest::load(&made.network).unwrap();
    assert_eq!(m, made.manifest);
    let roster = m.handoff().unwrap();
    assert_eq!((roster.committee_size, roster.fault_bound, roster.quorum), (4, 1, 3));
    let registrations = m.member_registrations().unwrap();
    let committee = Committee::new(roster, &m.member_pubkeys().unwrap(), m.ticket_bits, &registrations).unwrap();
    assert_eq!(committee.threshold, 2);
    // Registrations in another order are other members' keys.
    let mut swapped = registrations.clone();
    swapped.swap(0, 1);
    assert!(Committee::new(roster, &m.member_pubkeys().unwrap(), m.ticket_bits, &swapped).is_err());

    // The genesis the vault is opened with, and what the ledger begins with.
    let ledger = m.genesis_ledger().unwrap();
    assert!([POOL, NOTES].iter().all(|k| ledger.get(&key_of(k)).is_some()));
    assert_eq!(m.vault_address().unwrap(), vault_address(&m.program_id().unwrap(), &m.authority_pubkey().unwrap(), &m.namespace().unwrap()));
    m.cipherclerk_network_json().unwrap();

    // Every node's files are there, and each secret is its owner's alone.
    let configs: Vec<&PathBuf> = [&made.sequencer, &made.watchtower, &made.light_client].into_iter().chain(&made.committee).chain(&made.provers).collect();
    assert_eq!(configs.len(), 9);
    let mut ports = std::collections::BTreeSet::new();
    for path in configs {
        let c = RoleConfig::load(path).unwrap();
        assert!(ports.insert(c.bind_addr.clone()), "{} twice", c.bind_addr);
        assert_eq!(c.network_manifest, made.network);
        for key in [&c.secret_key_file, &c.payer_key_file, &c.member_master_seed_file].into_iter().flatten() {
            crate::config::load_secret_32(key).unwrap();
        }
        if let Some(i) = c.member_index {
            let key = crate::config::load_ed25519_signing_key(c.secret_key_file.unwrap()).unwrap();
            assert_eq!(hex::encode(key.verifying_key().to_bytes()), m.members[i as usize].ed25519_pubkey_hex);
        }
    }
    use std::os::unix::fs::PermissionsExt as _;
    // Those of the directory of names are in a directory of their own.
    let (mut dirs, mut files) = (vec![made.keys_dir.join("directory")], 0);
    assert_eq!(dirs[0].metadata().unwrap().permissions().mode() & 0o777, 0o700);
    for f in fs::read_dir(&made.keys_dir).unwrap() {
        let f = f.unwrap();
        if f.file_type().unwrap().is_file() {
            assert_eq!(f.metadata().unwrap().permissions().mode() & 0o777, 0o600, "{:?}", f.path());
        } else {
            assert_eq!(f.path(), dirs[0]);
        }
    }
    while let Some(d) = dirs.pop() {
        for f in fs::read_dir(&d).unwrap() {
            let f = f.unwrap();
            if f.file_type().unwrap().is_dir() { dirs.push(f.path()); continue }
            assert_eq!(f.metadata().unwrap().permissions().mode() & 0o777, 0o600, "{:?}", f.path());
            files += 1;
        }
    }
    assert!(files > 0);

    // Keys are never written over.
    let before = fs::read(made.keys_dir.join("operator.key")).unwrap();
    assert!(generate_cluster_configs(&o).unwrap_err().contains("not written over"));
    assert_eq!(fs::read(made.keys_dir.join("operator.key")).unwrap(), before);
}

/// What a vault keeps for good is refused where no batch could settle by it: a roster that no transaction holds, and on a cluster a window that is over before a batch is there.
#[test]
fn a_vault_that_could_not_settle_is_not_made() {
    let tmp = tempfile::tempdir().unwrap();
    let largest = (4..=MAX_MEMBERS as u32).take_while(|n| crate::l1::word_fits(*n, two_thirds_rule(*n, (n - 1) / 3)).is_ok()).last().unwrap();
    println!("the largest committee whose word fits: {largest}");
    assert!((20..40).contains(&largest));
    let of = |n: u32| KeygenOptions { committee_size: n, fault_bound: (n - 1) / 3, ..small(tmp.path().join("large")) };
    assert!(generate_cluster_configs(&of(largest + 1)).unwrap_err().contains("could settle no batch"));
    let on = |lease_slots, url: &str| KeygenOptions { lease_slots, l1_rpc_url: Some(url.into()), ..small(tmp.path().join(lease_slots.to_string())) };
    assert!(generate_cluster_configs(&on(100, "https://api.devnet.solana.com")).unwrap_err().contains("a lease of 100 slots on a cluster"));
    // Nothing was made of either.
    assert!(!tmp.path().join("large").exists() && !tmp.path().join("100").exists());
    generate_cluster_configs(&on(ON_A_CLUSTER[0], "https://api.devnet.solana.com")).unwrap();
    generate_cluster_configs(&on(100, "http://127.0.0.1:18899")).unwrap();
}

#[test]
fn committees_that_cannot_open_orders_are_refused() {
    let tmp = tempfile::tempdir().unwrap();
    for (n, f) in [(0, 0), (4, 2), (5, 2), (65, 1), (4, 4)] {
        let o = KeygenOptions { committee_size: n, fault_bound: f, ..small(tmp.path().join("net")) };
        assert!(generate_cluster_configs(&o).is_err(), "{n} members, {f} corrupt");
        assert!(!o.out_dir.join("keys").exists());
    }
    let made = generate_cluster_configs(&KeygenOptions { committee_size: 7, fault_bound: 2, ..small(tmp.path().join("net")) }).unwrap();
    assert_eq!(made.manifest.handoff().unwrap().quorum, 5);
}

/// A slab that no member could make its keys of is refused before anything is written, so the next try finds the directory free.
#[test]
fn more_tickets_than_a_slab_holds_are_refused_before_a_key_is_written() {
    let tmp = tempfile::tempdir().unwrap();
    for tickets in [2 * MOST_TICKETS, 1 << 31, 3, MOST_TICKETS - 1] {
        let o = KeygenOptions { tickets, ..small(tmp.path().join("net")) };
        let why = generate_cluster_configs(&o).unwrap_err();
        assert!(why.contains(&format!("--tickets {tickets}")) && why.contains("at most 65536"), "{why}");
        assert!(!o.out_dir.exists(), "{tickets} tickets left a directory");
    }
    generate_cluster_configs(&KeygenOptions { tickets: 4, ..small(tmp.path().join("net")) }).unwrap();
}

/// A network's directory that a program with another step book made: what stands in its manifest is that book's name of the ledger. No node of this program begins there,
/// whatever its role, and none leaves a log; nor does the faucet, and no wallet is told a name.
#[test]
fn a_program_with_another_book_does_not_begin_on_a_network() {
    use dsig_field::keccak::digest50_framed as digest50;
    let tmp = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&small(tmp.path().join("net"))).unwrap();
    let mine = made.manifest.clone();
    let (id, mut other) = (solana_key(&mine.vault_address().unwrap()), panzk_zkvm::solana_squared::step::step_book().book_digest().to_vec());
    let instance = |book: &[u8]| hex::encode(&digest50(b"solana-squared.step-instance/v1", &[&id, book])[..32]);
    assert_eq!(instance(&other), mine.step_instance_hex, "the name is of the vault and the book");
    other[0] ^= 1;
    let theirs = NetworkManifest { step_instance_hex: instance(&other), ..mine.clone() };
    theirs.save(&made.network).unwrap();

    let names_both = |e: String| assert!(e.contains("another ledger") && e.contains(&mine.step_instance_hex) && e.contains(&theirs.step_instance_hex), "{e}");
    let rt = tokio::runtime::Builder::new_multi_thread().enable_all().build().unwrap();
    for path in made.committee.iter().chain(&made.provers).chain([&made.sequencer, &made.watchtower, &made.light_client]) {
        let c = RoleConfig::load(path).unwrap();
        names_both(crate::core::NodeCore::open(&c, &theirs).err().unwrap());
        assert!(!c.wal_dir.exists(), "{}", c.wal_dir.display());
        names_both(rt.block_on(crate::net::run_daemon(c, theirs.clone())).unwrap_err());
    }
    let faucet = crate::faucet::FaucetOptions {
        network: made.network.clone(),
        key_file: made.keys_dir.join("faucet.key"),
        ledger: tmp.path().join("paid"),
        bind_addr: "127.0.0.1:0".into(),
        here: 1,
        above: 1,
        daily: 1,
        purse: None,
    };
    names_both(rt.block_on(crate::faucet::run(faucet)).unwrap_err());
    names_both(theirs.cipherclerk_network_json().unwrap_err());
    // A manifest that somebody wrote this program's names into is still of a vault of the other book: the address says so.
    let salt = [7; 8];
    let namespace = dsig_solana_wire::ledger_name::namespace(salt, &[9; 50]);
    let vault = vault_address(&mine.program_id().unwrap(), &mine.authority_pubkey().unwrap(), &namespace);
    let mut renamed = NetworkManifest { namespace_hex: hex::encode(namespace), vault_address_hex: hex::encode(vault), ..mine.clone() };
    renamed.name_ledger().unwrap();
    let e = renamed.step_chain().unwrap_err();
    assert!(e.contains("another ledger than the vault's") && e.contains(&renamed.namespace_hex), "{e}");
    // The program that made it does begin.
    crate::core::NodeCore::open(&RoleConfig::load(&made.light_client).unwrap(), &mine).unwrap();
}

#[test]
fn keygen_refuses_a_window_the_vault_cannot_open() {
    let tmp = tempfile::tempdir().unwrap();
    for wind_slots in [0, MAX_WIND_SLOTS, u64::MAX] {
        let dir = tmp.path().join(wind_slots.to_string());
        let options = KeygenOptions { wind_slots, lease_slots: 1, ..small(dir.clone()) };
        assert!(generate_cluster_configs(&options).unwrap_err().contains("wind slots"));
        assert!(!dir.exists());
    }
}

/// The operator can choose a proof vault without a genesis pool.
#[test]
fn a_proof_vault_can_begin_without_a_pool() {
    let tmp = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { pool: false, execution: L1ExecutionKind::in_room(ROOM), ..small(tmp.path().join("net")) }).unwrap();
    for mode in ["committee-fast-path", "step-ledger-run"] {
        assert!(serde_json::from_value::<L1ExecutionKind>(serde_json::json!({ "mode": mode })).is_err());
    }
    let network = made.manifest.cipherclerk_network_json().unwrap();
    assert_eq!(network["settledBy"], "proof");
    assert_eq!(network["l1Proved"], true);
    assert_eq!(network["l1Proofs"]["room"], ROOM);
    assert!(made.manifest.genesis_pool.is_none());
    assert!([POOL, NOTES].iter().all(|k| made.manifest.genesis_ledger().unwrap().get(&key_of(k)).is_none()));
}

/// `down` ends a localnet's process and its children by the number in its file, and leaves alone a process that has the number of one
/// that ended.
#[test]
fn down_ends_what_a_localnet_started_and_nothing_else() {
    use std::os::unix::fs::PermissionsExt as _;
    let tmp = tempfile::tempdir().unwrap();
    let dir = canonical(tmp.path()).unwrap();
    for sub in ["pids", "logs"] {
        fs::create_dir(dir.join(sub)).unwrap();
    }
    // Whoever keeps two versions gives them names of their own.
    let binary = dir.join("the-new-one");
    // A process with a child in its group, which says when both are there.
    fs::write(&binary, "#!/bin/sh\nsleep 600 &\necho $! > \"$3.child\"\nwait\n").unwrap();
    fs::set_permissions(&binary, fs::Permissions::from_mode(0o755)).unwrap();
    let config = dir.join("a.toml").to_string_lossy().into_owned();
    let p = LocalProcess { name: "a".into(), url: String::new(), binary, args: vec!["node".into(), "--config".into(), config.clone()] };
    let made = generate_cluster_configs(&small(dir.join("net"))).unwrap();
    let net = LocalnetHandle { dir: dir.clone(), manifest: made.manifest, processes: vec![p.clone()] };
    net.spawn(&p).unwrap();
    assert!(net.spawn(&p).unwrap_err().contains("runs already"));
    let child = loop {
        if let Some(c) = read_pid(Path::new(&format!("{config}.child"))) {
            break c;
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    assert!(command_line(child).is_some());

    let mut other = Command::new("sleep").arg("600").spawn().unwrap();
    fs::write(pid_file(&dir, "b"), other.id().to_string()).unwrap();
    let done = localnet_down(&dir).unwrap();
    assert!(done[0].starts_with("a (") && done[0].ends_with("stopped"), "{done:?}");
    assert!(done[1].contains("left alone"), "{done:?}");
    assert!(other.try_wait().unwrap().is_none(), "another program's process still runs");
    other.kill().unwrap();
    other.wait().unwrap();
    let begun = Instant::now();
    while command_line(child).is_some() {
        assert!(begun.elapsed() < Duration::from_secs(5), "the child was ended with its group");
        std::thread::sleep(Duration::from_millis(10));
    }
    assert!(fs::read_dir(dir.join("pids")).unwrap().next().is_none());
    assert!(localnet_down(&dir).unwrap().is_empty());
}

/// A vault that checks proofs is made with its key, and its sequencer takes no more into a batch than a proof has room for. The queue is taken in order, so the
/// first batch too large for its proof would have been the vault's last.
#[test]
fn a_batch_has_room_in_its_proof() {
    use crate::book::{DeskState, Draft, Entry, Env};
    use panzk_zkvm::solana_squared::Deposit;
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
    let digest = room.strip_prefix(&format!("{ROOM}:")).unwrap();
    let words: Vec<u64> = fs::read(dir.path().join("net").join(KEY_FILES[0])).unwrap().chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
    assert_eq!(hex::encode(sealed_key_digest(&words)), digest);
    let root = crate::bill::words(&dir.path().join("net").join(ROOT_FILES[0])).unwrap();
    let closing = crate::bill::words(&dir.path().join("net").join(crate::cli::CLOSING_FILES[0])).unwrap();
    assert_eq!(m.execution.keys().unwrap(), [&words, &root, &closing].map(|k| sealed_key_digest(k)));
    assert_eq!(m.execution.tree().unwrap(), Some(crate::core::tree_keys().unwrap().digest()));
    assert!(m.execution.takes_roots() && m.genesis_pool.as_ref().unwrap().proved.is_some());
    assert_eq!(NetworkManifest::load(&dir.path().join("net/network.toml")).unwrap().execution, m.execution);
    // Keygen derives this from a real proof. The sequencer reads the emitted key.
    assert_eq!(crate::core::vault_key(&m).unwrap(), crate::core::l1_key(&m, ROOM).unwrap());
    let mut wrong = m.clone();
    let L1ExecutionKind::L1ZkProof { room, .. } = &mut wrong.execution;
    *room = format!("{ROOM}:{}", "00".repeat(32));
    assert!(crate::core::check_keys(&wrong, RoleKind::Sequencer, false).unwrap_err().contains("another key"));

    let mut env = Env::new(&m, None, dir.path()).unwrap();
    let state = DeskState::genesis(&env, &m).unwrap();
    // To addresses that nobody has here, which is the kind of entry a small room has none of.
    let entries: Vec<Entry> = (0..64u8).map(|i| Entry { of: Deposit::value(1_000, solana_key(&[i + 1; 32])), brings: vec![] }).collect();
    let fits = (0..=64).take_while(|n| Draft::new(&mut env, &state, &entries[..*n]).is_ok()).count() - 1;
    println!("{fits} such deposits in a batch");
    assert!((1..64).contains(&fits), "{fits}");
    let why = Draft::new(&mut env, &state, &entries[..fits + 1]).err().unwrap();
    assert!(why.contains("no room left"), "{why}");
}

/// `localnet up` has what `keygen` has, and a network by its name, whose stakes open orders for every quorum and for no third.
#[test]
fn a_localnet_has_the_producers_it_is_asked_for() {
    let of = |words: &[&str]| {
        let cli = Cli::try_parse_from(["solana-squared", "localnet", "up", "--dir", "net"].iter().chain(words)).unwrap();
        let Commands::Localnet { action } = cli.command else { panic!("a localnet") };
        action.options().unwrap()
    };
    let (plain, new) = (of(&[]), LocalnetOptions::new("net"));
    assert_eq!(plain.execution, L1ExecutionKind::in_room("venues"));
    assert_eq!(new.execution, plain.execution);
    assert_eq!(of(&["--profile", "one-sequencer"]).execution, plain.execution);
    assert_eq!(of(&["--profile", "alpenglow"]).execution, plain.execution);
    for args in [vec!["keygen", "--help"], vec!["localnet", "up", "--help"]] {
        let help = Cli::try_parse_from(std::iter::once("solana-squared").chain(args)).err().unwrap().to_string();
        assert!(!help.contains("--execution"), "a network settles in one way: {help}");
    }
    assert_eq!((&plain.producers, plain.slot_orders, plain.pool, plain.slot_len, plain.max_seqs), (&new.producers, false, true, SLOT_LEN, MAX_SEQS));
    let named = of(&["--profile", "samasika"]);
    assert_eq!((named.producers.len(), named.slot_orders, named.pool, named.slot_len, &named.execution), (4, true, true, 1, &L1ExecutionKind::in_room(ROOM)));
    assert!(named.producers.iter().all(|s| 3 * s < named.producers.iter().sum()), "any one may be away");
    assert!(Seating::by_stake(named.seats, &named.producers).is_some());
    // A deposit has the lease to get into a block, and half of it is for the blocks before that one. A gap as long as the other half is not to be met with, whatever a slot's length.
    for len in [1, SLOT_LEN] {
        let gap = own_lease(&named.producers, len) / 2 / len;
        assert!((1.0 - 1.0 / MEAN_GAP as f64).powf(gap as f64) < 1e-9, "{gap} slots without a block");
    }
    assert_eq!(own_lease(&plain.producers, plain.slot_len), PROVING_LEASE_SLOTS);
    let alpenglow = of(&["--profile", "alpenglow"]);
    assert_eq!((alpenglow.producers.len(), alpenglow.slot_orders, alpenglow.slot_len, alpenglow.execution), (4, true, 1, L1ExecutionKind::in_room(ROOM)));
    let other = of(&["--profile", "samasika", "--producers", "40,25,20,10,5", "--slot-len", "3", "--seats", "20", "--max-seqs", "64", "--no-pool", "--relays", "0"]);
    assert_eq!((&other.producers[..], other.slot_len, other.seats, other.max_seqs, other.pool, other.relays), (&[40, 25, 20, 10, 5][..], 3, 20, 64, false, Some(0)));
}

/// Multi-seat staked `keygen` with `--ticket-bits 12` and pool enabled generates:
/// - a single-use GGM `ticket_slab` (4096 tickets across all 4 seats),
/// - `flow_epoch_key_hex` and per-seat `committee-<i>.flow.key` files wired into every committee seat's `flow_secret_file`,
/// - two distinct seat-vouched `dregg-onion` HORNET relays (`--relays 2`, default when `n >= 3`), and
/// - pinned `--trampoline-program-id`, while `--relays 0` disables relays cleanly.
#[test]
fn multi_seat_keygen_enables_tickets_flow_keys_and_two_relays() {
    use panzk_zkvm::solana_squared::flow_curve::FlowSeatSecret;

    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("multiseat");
    let trampoline = Pubkey::new_from_array([0x7a; 32]);
    let cli = Cli::try_parse_from([
        "solana-squared",
        "keygen",
        "--out-dir",
        out.to_str().unwrap(),
        "--producers",
        "30,25,25,20",
        "--seats",
        "5",
        "--ticket-bits",
        "12",
        "--tickets",
        "4096",
        "--trampoline-program-id",
        &trampoline.to_string(),
        "--relays",
        "2",
        "--max-seqs",
        "4",
    ])
    .unwrap();
    run_cli(cli).unwrap();

    let m = NetworkManifest::load(out.join("network.toml")).unwrap();
    assert_eq!(m.trampoline_program_id().unwrap(), Some([0x7a; 32]));
    assert_eq!(m.cipherclerk_network_json().unwrap()["trampoline"], serde_json::json!(hex::encode([0x7a; 32])));
    assert_eq!(m.cipherclerk_network_json().unwrap()["rosterOrQaxRoot"], serde_json::json!(hex::encode(m.roster_or_qax_root().unwrap())));
    // The Rust program opens a vault of producers with no committee at all. Lean's has the trampoline and the roster there, and is the vault's once it has all that a network sends.
    let none = [0u8; dsig_solana_wire::bridge_vault::HANDOFF_BODY];
    assert!(matches!(&m.execution, L1ExecutionKind::L1ZkProof { room, .. } if room.starts_with("venues:")));
    assert!(!m.execution.keys().unwrap().is_empty());
    let body = m.vault_committee().unwrap();
    let of_lean = [&[0; 8][..], &[0x7a; 32], &m.roster_or_qax_root().unwrap(), &[0; 44]].concat();
    assert_eq!(body[..], if crate::vault_program::lacks(&m).is_empty() { of_lean } else { none.to_vec() });
    let held = dsig_solana_wire::bridge_vault::Handoff::from_body(m.vault_address().unwrap(), &body);
    assert!(m.is_with(&held));
    assert_eq!(m.producers.as_ref().unwrap().list.len(), 4);

    // Single-use GGM ticket slab (4096 tickets, threshold 3 of 4 seats) opens cleanly on every seat.
    let slab = m.ticket_slab.as_ref().expect("multi-seat ticket_slab");
    assert_eq!((slab.tickets, slab.threshold, slab.roots_hex.len()), (4096, 3, 4));
    let tickets = crate::tickets::Tickets::of(&m).unwrap().expect("valid ticket slab");
    let handoff = m.handoff().unwrap();

    // FlowCurve epoch key + per-seat `committee-<i>.flow.key` wired into every committee seat's `RoleConfig`.
    let pool = m.genesis_pool.as_ref().expect("genesis_pool");
    let flow_key = pool.flow_key().unwrap().expect("multi-seat flow_epoch_key");
    assert_eq!(flow_key.seat_pubkeys.len(), 4);
    for i in 0..4u32 {
        let cfg = RoleConfig::load(out.join(format!("committee-{i}.toml"))).unwrap();
        let flow_file = cfg.flow_secret_file.as_ref().expect("committee flow_secret_file");
        assert!(flow_file.exists(), "missing {}", flow_file.display());
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt as _;
            assert_eq!(fs::metadata(flow_file).unwrap().permissions().mode() & 0o777, 0o600);
        }
        let secret = FlowSeatSecret::from_bytes(&fs::read(flow_file).unwrap()).unwrap();
        assert_eq!(u32::from(secret.seat), i);
        assert!(secret.is_of(&flow_key));
        let master = crate::config::load_secret_32(cfg.member_master_seed_file.as_ref().unwrap()).unwrap();
        crate::tickets::Keys::open(&tickets, &handoff, i, &master, &Default::default()).unwrap();
    }

    // Two distinct seat-vouched `dregg-onion` relays + light-client onion door + cluster.toml relay hosts.
    let relays = m.relays.as_ref().expect("2 seat-vouched relays");
    assert_eq!((relays.first.seat, relays.second.seat), (1, 2));
    crate::onion::OnionRoute::of(&m).unwrap();
    let lc = RoleConfig::load(out.join("light-client.toml")).unwrap();
    assert!(lc.onion_bind_addr.is_some() && lc.onion_key_file.as_ref().is_some_and(|p| p.exists()));
    let cluster = ClusterManifest::load(out.join("cluster.toml")).unwrap();
    assert!(cluster.relays.is_some());

    // `--relays 0` disables relays cleanly, and invalid relay / ticket counts are refused.
    let no_relays = generate_cluster_configs(&KeygenOptions {
        producers: vec![30, 25, 25, 20],
        seats: 5,
        tickets: 64,
        relays: Some(0),
        max_seqs: 2,
        max_rounds: 1,
        ..KeygenOptions::new(tmp.path().join("no-relays"))
    })
    .unwrap();
    assert!(no_relays.manifest.relays.is_none());
    assert!(RoleConfig::load(&no_relays.light_client).unwrap().onion_bind_addr.is_none());
    assert!(ClusterManifest::load(&no_relays.cluster).unwrap().relays.is_none());
    assert!(generate_cluster_configs(&KeygenOptions { relays: Some(1), ..small(tmp.path().join("bad-relays-1")) }).is_err());
    assert!(generate_cluster_configs(&KeygenOptions { committee_size: 1, fault_bound: 0, relays: Some(2), ..small(tmp.path().join("bad-relays-small")) }).is_err());
    assert!(generate_cluster_configs(&KeygenOptions { tickets: 300, ..small(tmp.path().join("bad-tickets")) }).is_err());
}

/// What strangers are shown is the whole network and nothing of where its nodes are, and it reads back as the manifest that a user needs.
#[test]
fn strangers_are_shown_the_network_and_not_its_nodes() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, public_url: Some("https://net.example/node".into()), ..KeygenOptions::new(dir.path()) }).unwrap();
    let shown = NetworkManifest::load(&made.network).unwrap().for_strangers();
    let text = serde_json::to_string(&shown).unwrap();
    assert!(!text.contains("127.0.0.1") || shown.l1_rpc_url.contains("127.0.0.1") && text.matches("127.0.0.1").count() == 1, "{text}");
    // As a front gives it, on a port of this machine.
    let front = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}/node", front.local_addr().unwrap());
    let says = std::thread::spawn(move || {
        use std::io::{Read as _, Write as _};
        let (mut c, _) = front.accept().unwrap();
        let mut asked = [0; 1 << 10];
        let n = c.read(&mut asked).unwrap();
        let body = format!("{{\"ok\":{text}}}");
        c.write_all(format!("HTTP/1.1 200 OK\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len()).as_bytes()).unwrap();
        String::from_utf8_lossy(&asked[..n]).to_string()
    });
    let m = NetworkManifest::load(&url).unwrap();
    assert!(says.join().unwrap().starts_with("GET /node/manifest "));
    assert_eq!((&m.light_client_url, m.handoff().unwrap(), m.genesis_ledger().unwrap().commitment()), (&url, shown.handoff().unwrap(), shown.genesis_ledger().unwrap().commitment()));
    m.step_chain().unwrap();
}

/// A node whose studio has other programs than the network's does not begin, and says which.
#[test]
fn a_node_with_other_guests_is_told_so() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir.path()) }).unwrap();
    let cfg = RoleConfig::load(&made.light_client).unwrap();
    let other = NetworkManifest { studio_key_hex: "ab".repeat(50), ..made.manifest.clone() };
    assert!(crate::core::NodeCore::open(&cfg, &other).err().unwrap().contains("the network's studio is under the key abab"));
    crate::core::NodeCore::open(&cfg, &made.manifest).unwrap();
}

/// Every command of ours in the guide, a line each, with the page it is on. A placeholder stays as it is.
fn guide_commands() -> Vec<(String, Vec<String>)> {
    let guide = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../docs/guide");
    let mut found = vec![];
    for page in std::fs::read_dir(&guide).unwrap().map(|e| e.unwrap().path()).filter(|p| p.extension().is_some_and(|e| e == "md")) {
        let text = std::fs::read_to_string(&page).unwrap().replace("\\\n", " ");
        let (mut fenced, mut said) = (false, vec![]);
        for line in text.lines() {
            if line.trim_start().starts_with("```") {
                fenced = !fenced;
            } else if fenced {
                // `N="--network net/network.toml"`, and `$N` further down.
                if let Some((name, value)) = line.trim().split_once('=').filter(|(n, _)| !n.is_empty() && n.bytes().all(|c| c.is_ascii_uppercase())) {
                    said.push((format!("${name}"), value.split('#').next().unwrap().trim().trim_matches('"').to_owned()));
                    continue;
                }
                let line = line.split_whitespace().map(|w| said.iter().rev().find(|(n, _)| n == w).map_or(w, |(_, v)| v.as_str())).collect::<Vec<_>>().join(" ");
                let words = line.split('#').next().unwrap().split_whitespace().map(|w| w.trim_matches(|c| "()\"".contains(c)).to_owned());
                let ours = words.skip_while(|w| w != "$S" && w != "solana-squared" && !w.ends_with("/solana-squared")).skip(1).take_while(|w| !["&&", "|", ";", "&"].contains(&w.as_str())).collect::<Vec<_>>();
                if !ours.is_empty() {
                    found.push((page.file_name().unwrap().to_string_lossy().into_owned(), ours));
                }
            }
        }
    }
    found
}

/// Every command that the guide gives is one of this program's, with flags that it has and all that it cannot do without.
#[test]
fn guide_commands_are_this_programs() {
    use clap::CommandFactory as _;
    let (mut root, commands) = (Cli::command(), guide_commands());
    root.build();
    assert!(commands.len() > 30, "{} commands found", commands.len());
    let mut wrong = vec![];
    for (page, words) in &commands {
        let (mut at, mut rest) = (&root, words.as_slice());
        while let Some(sub) = rest.first().and_then(|w| at.find_subcommand(w)) {
            (at, rest) = (sub, &rest[1..]);
        }
        let said = words.join(" ");
        if at.has_subcommands() {
            wrong.push(format!("{page}: no such command: {said}"));
            continue;
        }
        let flags: Vec<&str> = rest.iter().filter_map(|w| w.trim_start_matches('[').strip_prefix("--")).map(|w| w.trim_end_matches(']').split('=').next().unwrap()).collect();
        for f in &flags {
            if !at.get_arguments().any(|a| a.get_long() == Some(f)) {
                wrong.push(format!("{page}: no flag --{f}: {said}"));
            }
        }
        for a in at.get_arguments().filter(|a| a.is_required_set()) {
            if let Some(long) = a.get_long().filter(|l| !flags.contains(l)) {
                wrong.push(format!("{page}: --{long} is missing: {said}"));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Whoever follows the public network by the guide builds a version that reads its batches: this one, or the commit that the page names. A change of the header
/// that leaves the public network behind has to say so there, and a new public network has its length here.
#[test]
fn the_guide_names_a_version_that_reads_the_public_networks_batches() {
    /// Half the length of `header_hex` in `https://solsqrd.dregg.pro/node/light/batch/0`, on 24 December 2026.
    const PUBLIC: usize = 410;
    let page = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../docs/guide/following.md")).unwrap();
    let ours = crate::wire::read_header(&[0; PUBLIC]);
    assert_eq!(ours.is_err(), page.contains("git checkout "), "this version and the public network's batches: {:?}", ours.err());
}

/// The page of the local network has every flag of `localnet up`.
#[test]
fn guide_has_every_flag_of_a_local_network() {
    use clap::CommandFactory as _;
    let root = Cli::command();
    let up = root.find_subcommand("localnet").and_then(|c| c.find_subcommand("up")).unwrap();
    let page = std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../docs/guide/localnet.md")).unwrap();
    let missing: Vec<_> = up.get_arguments().filter_map(|a| a.get_long()).filter(|f| !page.contains(&format!("--{f}"))).collect();
    assert!(missing.is_empty(), "not in docs/guide/localnet.md: {missing:?}");
}

#[test]
fn demo_flags_and_credentials_faucet_wire_cleanly() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 1,
        max_rounds: 1,
        ticket_bits: 1,
        credentials: true,
        credentials_faucet: Some("http://127.0.0.1:18890".into()),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let gc = made.manifest.genesis_credentials.as_ref().expect("genesis_credentials enabled");
    assert!(!gc.issuer_pubkey_hex.is_empty());
    let seq_cfg = RoleConfig::load(&made.sequencer).unwrap();
    assert_eq!(
        seq_cfg.credentials.as_ref().and_then(|c| c.faucet.as_deref()),
        Some("http://127.0.0.1:18890")
    );

    let cli = Cli::try_parse_from(["solana-squared", "localnet", "up", "--dir", "net", "--demo"]).unwrap();
    let Commands::Localnet { action } = cli.command else { panic!("expected localnet") };
    let opts = action.options().unwrap();
    assert!(opts.credentials && opts.pool && opts.demo_dealer);

    let mint = format!("{}:6", Pubkey::new_from_array([55; 32]));
    for explicit in [false, true] {
        let mut args = vec!["solana-squared", "localnet", "up", "--dir", "net", "--demo", "--bridge-mint", &mint, "--no-pool", "--no-agent"];
        if explicit { args.push("--credentials"); }
        let Commands::Localnet { action } = Cli::try_parse_from(args).unwrap().command else { panic!("expected localnet") };
        let opts = action.options().unwrap();
        assert_eq!(opts.bridged_mints, [crate::config::BridgedMint::of(&[55; 32], 6)]);
        assert!(!opts.demo_dealer && !opts.pool);
        assert_eq!(opts.credentials, explicit);
    }

    let seed_cli = Cli::try_parse_from([
        "solana-squared",
        "seed-demo",
        "--dir",
        "net",
        "--payer-key",
        "net/keys/payer.key",
    ])
    .unwrap();
    assert!(matches!(seed_cli.command, Commands::SeedDemo(_)));
}

/// A network that proofs settle and that names no circuits is told so and how, by `bootstrap` before it reads a key or pays anybody, and by the embedded L1.
#[test]
fn a_proof_network_without_its_circuits_is_not_opened() {
    let tmp = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&small(tmp.path().join("net"))).unwrap();
    let unnamed = crate::l1::clean::Programs { stake: [1; 32], decider: [2; 32], batch_verifiers: Vec::new(), batch_circuit: [0; 32], escape_circuit: [0; 32], epoch_key_hash: [0; 32], force_window: 1, forced_fee: 0, seal_window_log2: 0, crossing: None, escape_verifier: None, allow_forced_public_tx: false };
    let m = NetworkManifest { custody: Some(unnamed), ..made.manifest.clone() };
    m.save(&made.network).unwrap();
    let net = made.network.parent().unwrap();
    let e = crate::bootstrap::bootstrap(net, &net.join("no-such-key.json"), None, false, 0, 0).unwrap_err();
    assert!(e.contains("SOLANA_SQUARED_BATCH_CIRCUIT"), "{e}");
    let e = bootstrap_l1(&m, crate::vault_program::LEAN, &made.keys_dir).err().unwrap();
    assert!(e.contains("SOLANA_SQUARED_BATCH_CIRCUIT"), "{e}");
}

/// The members of a custody network have their one-time keys from keygen, each with its record beside it, and the vault on L1 opens with the committee that they are.
#[test]
fn a_custody_vault_opens_with_the_seats_quorum_key() {
    use crate::quorum_seat::{MOST_BATCHES, Quorum, SeatKeys};
    let tmp = tempfile::tempdir().unwrap();
    let options = |dir: &str| KeygenOptions {
        custody: true,
        pool: false,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(tmp.path().join(dir))
    };
    let mut made = generate_cluster_configs(&options("net")).unwrap();
    let inst = made.manifest.clone().name_ledger().unwrap().instance();
    let mut keys = vec![];
    for (i, path) in made.committee.iter().enumerate() {
        let file = RoleConfig::load(path).unwrap().step_key_file.expect("a member's step_key_file");
        assert_eq!(file, made.keys_dir.join(format!("committee-{i}.step.key")));
        keys.push(SeatKeys::open(&file, &inst).unwrap().vk(0));
    }
    let quorum = made.manifest.handoff().unwrap().quorum;
    let root = Quorum::each(keys, quorum.into()).unwrap().root();
    assert_eq!((made.manifest.step_quorum().unwrap().unwrap().root(), made.manifest.roster_or_qax_root().unwrap()), (root, root));
    assert!([&made.sequencer, &made.light_client].iter().all(|c| RoleConfig::load(c).unwrap().step_key_file.is_none()));
    assert_eq!(NetworkManifest::load(&made.network).unwrap(), made.manifest);

    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    let l = crate::cli::bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(crate::vault_program::LEAN)).unwrap();
    assert_eq!(l.head().unwrap().committee, root);
    // The nodes go by the roster of those members, and see that it has the vault.
    let held = crate::l1::L1Adapter::observe_vault(&l).unwrap().roster.to_handoff().unwrap();
    assert!(held == made.manifest.handoff().unwrap() && made.manifest.is_with(&held));

    // More batches in an epoch than its members have numbers for, and a network without such a vault.
    let e = generate_cluster_configs(&KeygenOptions { max_seqs: MOST_BATCHES + 1, ..options("long") }).unwrap_err();
    assert!(e.contains("one-time key"), "{e}");
    let plain = generate_cluster_configs(&small(tmp.path().join("plain"))).unwrap();
    assert!(plain.manifest.step_quorum().unwrap().is_none() && RoleConfig::load(&plain.committee[0]).unwrap().step_key_file.is_none());
}

fn workshop() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..")
}

/// What `scripts/stage-helius-devnet.sh` says when it is run with `args`, and whether it ended well.
fn stage(args: &[&str], env: &[(&str, &Path)]) -> (bool, String) {
    let mut c = std::process::Command::new("bash");
    c.arg(workshop().join("scripts/stage-helius-devnet.sh")).args(args).env("SSQ_NETWORK_NAME", "devnet").envs(env.iter().copied());
    let o = c.output().expect("bash runs the staging script");
    (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr))
}

/// Every command of this program that the staging script runs, as its dry run prints them, is one that this program takes, with those flags and those values.
#[test]
fn the_staging_script_runs_commands_of_this_program() {
    const BIN: &str = "/release/solana-squared";
    let dir = tempfile::tempdir().unwrap();
    let at = std::fs::canonicalize(dir.path()).unwrap();
    let mut seen = std::collections::BTreeSet::new();
    let to = Pubkey::new_from_array([7; 32]).to_string();
    let deploy = vec!["--vault", "checks", "deploy"];
    for sub in [vec![], vec!["--vault", "checks"], vec!["seed"], vec!["maker"], vec!["journey"], vec!["sync-manifest"], vec!["upgrade"], deploy.clone(), vec!["--sweep-to", &to, "--give-up-vault", "--erase", "teardown"], vec!["--producer-hours", "18", "refill"], vec!["--producer-hours", "18", "bootstrap"], vec!["--lottery-only", "network"]] {
        let args = [&["--dry-run", "--rev", "trial1", "--web", "trial1", "--bin", BIN, "--deploy-dir", at.to_str().unwrap()][..], &sub[..]].concat();
        // What earlier networks left there is named by its address on Solana.
        let there = Pubkey::new_from_array([9; 32]).to_string();
        let shared: Vec<_> = ["SSQ_SHARED_VAULT", "SSQ_SHARED_TRAMPOLINE", "SSQ_SHARED_VERIFIER", "SSQ_SEALER"].into_iter().map(|v| (v, Path::new(&there))).collect();
        let limit = [("SSQ_REFILL_LAMPORTS_A_DAY", Path::new("5000000000")), ("SSQ_REFILL_KEY", Path::new("/keys/refill.json"))];
        let (ok, said) = stage(&args, if sub == ["--vault", "checks"] { &shared } else if sub.last() == Some(&"refill") { &limit } else { &[] });
        if said.contains(" keygen ") {
            // Which clock a network has is said once and for good, and the length of a slot goes with it.
            let lottery = sub.contains(&"--lottery-only");
            assert!(said.contains(" --lottery-only") == lottery && said.contains(if lottery { "--slot-len 2 " } else { "--slot-len 1 " }), "{said}");
        }
        if sub.contains(&"--producer-hours") {
            assert!(said.contains("--producer-hours 18") && (sub[2] != "refill" || said.contains("--most-lamports-a-day 5000000000")), "{said}");
        }
        assert!(ok, "{sub:?}: {said}");
        let named = ["--program-id", "--trampoline-program-id", "--exit-verifier", "--sealer"].map(|f| said.contains(&format!("{f} {there}")));
        assert_eq!(named, [sub == ["--vault", "checks"]; 4], "{said}");
        // `deploy` is every step, in the order in which one needs the other: the journey before a maker stands, and a gate only when one does.
        if sub == deploy {
            let steps: Vec<&str> = said.lines().filter_map(|l| l.split("] == ").nth(1)).filter(|l| !l.contains(": done")).collect();
            let want = ["release", "network", "bill", "program", "bootstrap", "up", "stage", "journey", "maker", "maker-stands", "playwright", "maker-stands", "stranger"];
            assert_eq!(steps, want, "{said}");
            assert!(said.contains(" keygen ") && !said.contains("localnet up --dir"), "{said}");
            let mut fronts = 0;
            for block in said.split(".toml (mode 644):\n").skip(1) {
                let lines: Vec<_> = block.lines().map_while(|l| l.strip_prefix("  | ")).collect();
                let front: toml::Value = toml::from_str(&lines.join("\n")).unwrap();
                if front.get("node").is_none() { continue; }
                let aliases = front["also"].as_array().unwrap();
                assert_eq!(aliases.len(), 1);
                assert_eq!(aliases[0]["at"].as_str(), Some("/play"));
                for key in ["node", "others", "faucet", "explorer", "sequencer", "limits"] {
                    assert_eq!(aliases[0].get(key), front.get(key), "{key}");
                }
                // The front takes the file, and has somebody to ask while the light client is away.
                let taken: crate::front::FrontConfig = toml::from_str(&lines.join("\n")).unwrap();
                assert!(!taken.others.is_empty() && !taken.others.contains(&taken.node), "{said}");
                fronts += 1;
            }
            assert!(fronts >= 2, "{said}");
        }
        for line in said.lines().filter(|l| l.contains(BIN)) {
            // As `printf %q` writes a word: with a backslash before what a shell would read as something else.
            let words: Vec<String> = line.split(BIN).nth(1).unwrap().split_whitespace().map(|w| w.trim_end_matches(')').replace('\\', "")).collect();
            if let Err(e) = Cli::try_parse_from(std::iter::once("solana-squared".to_string()).chain(words.clone())) {
                panic!("the staging script runs `{}`, and this program says: {e}", words.join(" "));
            }
            seen.insert(words[0].clone());
        }
    }
    assert_eq!(seen.into_iter().collect::<Vec<_>>(), ["bootstrap", "check", "explorer", "faucet", "front", "journey", "keygen", "manifest", "node", "onion-gateway", "onion-relay", "refill", "seed-demo", "sweep", "wal", "watch"]);
}

/// Money leaves the funder by itself only when somebody said how much and switched it on: without a number there is no refill, and with one the swap writes a timer that nothing starts.
#[test]
fn the_staging_script_prepares_a_refill_and_does_not_start_it() {
    let dir = tempfile::tempdir().unwrap();
    let at = std::fs::canonicalize(dir.path()).unwrap();
    let run = |sub: &str, env: &[(&str, &Path)]| stage(&["--dry-run", "--rev", "trial1", "--web", "trial1", "--bin", "/release/solana-squared", "--deploy-dir", at.to_str().unwrap(), sub], env);
    let (ok, said) = run("refill", &[]);
    assert!(!ok && said.contains("SSQ_REFILL_LAMPORTS_A_DAY"), "{said}");
    let (ok, said) = run("swap", &[]);
    assert!(ok && said.contains("no refill is prepared") && !said.contains("solana2-refill"), "{said}");
    // The funder's key may replace the vault's program: nothing takes it for this unasked.
    let limit = ("SSQ_REFILL_LAMPORTS_A_DAY", Path::new("5000000000"));
    let (ok, said) = run("refill", &[limit]);
    assert!(!ok && said.contains("SSQ_REFILL_KEY"), "{said}");
    assert!(run("swap", &[limit]).1.contains("no refill is prepared"));
    let (ok, said) = run("swap", &[limit, ("SSQ_REFILL_KEY", Path::new("/keys/refill.json"))]);
    assert!(said.contains("--funder-key /keys/refill.json"), "{said}");
    assert!(ok && said.contains("solana2-refill.timer (mode 644)") && said.contains("--most-lamports-a-day 5000000000") && said.contains("prepared and OFF"), "{said}");
    // Nodes that all answer may refuse each other the next batch: a swap stands only when batches follow it.
    assert!(said.contains("2 batches made after the restart"), "{said}");
    let started = said.lines().find(|l| l.contains("7. Start unified")).unwrap();
    assert!(!started.contains("refill"), "{started}");
}

/// The staging script runs the watch over the staged network and over the public one with the command of the env file, which is in a file of its owner's and in nothing that the script prints; and
/// says who is told. Without a command it says that nobody is.
#[test]
fn the_staging_script_says_whether_anybody_is_told() {
    let dir = tempfile::tempdir().unwrap();
    let at = std::fs::canonicalize(dir.path()).unwrap();
    let env = at.join("operator.env");
    let run = |sub: &str| {
        let (ok, said) = stage(&["--dry-run", "--rev", "trial1", "--web", "trial1", "--bin", "/release/solana-squared", "--deploy-dir", at.to_str().unwrap(), sub], &[]);
        assert!(ok, "{sub}: {said}");
        said
    };
    for sub in ["up", "swap", "status"] {
        let said = run(sub);
        assert!(said.contains("NOBODY IS TOLD") && !said.contains("--tell"), "{sub}: {said}");
    }
    std::fs::write(&env, "SSQ_TELL_CMD='notify --token s3cret'\n").unwrap();
    for (sub, unit) in [("up", "ssqnew-watch-died.service"), ("swap", "solana2-watch-died.service")] {
        let said = run(sub);
        assert!(said.contains(&format!("OnFailure={unit}")) && said.contains("/tell.sh --told ") && said.contains("--died") && said.contains("--node prover-0="), "{sub}: {said}");
        assert!(!said.contains("NOBODY IS TOLD") && !said.contains("s3cret"), "{sub}: {said}");
    }
    assert!(!run("status").contains("NOBODY IS TOLD"));
    // By push, the file for a phone leaves out what the watch says in detail, and no line that is printed has the topic.
    let topic = at.join("topic");
    std::fs::write(&topic, "0123456789abcdef0123").unwrap();
    std::fs::write(&env, format!("SSQ_NTFY_TOPIC_FILE={}\n", topic.display())).unwrap();
    let said = run("up");
    assert!(said.contains("/tell.sh --told ") && said.contains("In detail:/ ||") && !said.contains("NOBODY IS TOLD") && !said.contains("0123456789abcdef"), "{said}");
}

/// `scripts/follow-network.sh` pins the manifest by SHA-256 (never fetching from a server), sets crash/reboot restart, memory and disk limits, and runs valid `follow` and `watch` commands with `--tell` redaction.
#[test]
fn the_follower_script_pins_manifest_limits_resources_and_runs_this_programs_commands() {
    use sha2::{Digest as _, Sha256};
    const BIN: &str = "/release/solana-squared";
    let dir = tempfile::tempdir().unwrap();
    let at = std::fs::canonicalize(dir.path()).unwrap();
    let made = generate_cluster_configs(&small(at.join("net"))).unwrap();
    let manifest = at.join("devnet.toml");
    made.manifest.for_strangers().save(&manifest).unwrap();
    let sha = hex::encode(Sha256::digest(std::fs::read(&manifest).unwrap()));
    let fdir = at.join("keeper");

    let run = |args: &[&str], env: &[(&str, &str)]| {
        let mut c = std::process::Command::new("bash");
        c.arg(workshop().join("scripts/follow-network.sh")).args(args).envs(env.iter().copied());
        let o = c.output().expect("bash runs follow-network.sh");
        (o.status.success(), String::from_utf8_lossy(&o.stdout).into_owned() + &String::from_utf8_lossy(&o.stderr))
    };

    // Refuses missing digest, wrong digest, and HTTP URLs for --manifest.
    let (ok, said) = run(&["--dry-run", "--dir", fdir.to_str().unwrap(), "--bin", BIN, "--manifest", manifest.to_str().unwrap(), "plan"], &[]);
    assert!(!ok && said.contains("--manifest-sha256"), "{said}");
    let (ok, said) = run(&["--dry-run", "--dir", fdir.to_str().unwrap(), "--bin", BIN, "--manifest", manifest.to_str().unwrap(), "--manifest-sha256", &"11".repeat(32), "plan"], &[]);
    assert!(!ok && said.contains("sha256 mismatch"), "{said}");
    let (ok, said) = run(&["--dry-run", "--dir", fdir.to_str().unwrap(), "--bin", BIN, "--manifest", "https://solsqrd.dregg.pro/node", "--manifest-sha256", &sha, "plan"], &[]);
    assert!(!ok && said.contains("refusing server URL"), "{said}");

    // Dry run without alerts: checks restart, reboot, memory/disk limits, manifest pin, 1-minute watch, and parses every emitted `solana-squared` command.
    let base_args = [
        "--dry-run", "--dir", fdir.to_str().unwrap(), "--bin", BIN,
        "--manifest", manifest.to_str().unwrap(), "--manifest-sha256", &sha,
        "--url", "https://solsqrd.dregg.pro/node", "--memory-max", "2G", "--disk-limit", "20G",
        "plan",
    ];
    let (ok, said) = run(&base_args, &[]);
    assert!(ok, "{said}");
    for want in [
        "Restart=always", "WantedBy=default.target", "MemoryMax=2G", "MemorySwapMax=0",
        "--max-disk 20G", &format!("--manifest-sha256 {sha}"), "--only-nodes",
        "--node follower-0=http://127.0.0.1:18820", "--behind-s 60", "NOBODY IS TOLD",
    ] {
        assert!(said.contains(want), "missing {want:?} in:\n{said}");
    }
    assert!(!said.contains("--tell"), "{said}");

    // With SSQ_NTFY_TOPIC_FILE: wires --tell, --told, OnFailure watch-died, and never leaks the topic.
    let topic = at.join("topic");
    std::fs::write(&topic, "fedcba9876543210abcd").unwrap();
    let (ok, said) = run(&base_args, &[("SSQ_NTFY_TOPIC_FILE", topic.to_str().unwrap())]);
    assert!(ok, "{said}");
    assert!(said.contains("OnFailure=solana2-follower-watch-died.service") && said.contains("/tell.sh --told ") && said.contains("--died"), "{said}");
    assert!(!said.contains("NOBODY IS TOLD") && !said.contains("fedcba9876543210"), "{said}");

    // Every ExecStart command invoking BIN parses cleanly with Cli::try_parse_from.
    let mut seen = std::collections::BTreeSet::new();
    for line in said.lines().filter(|l| l.contains("ExecStart=") && l.contains(BIN)) {
        let words: Vec<String> = line.split(BIN).nth(1).unwrap().split_whitespace().map(str::to_owned).collect();
        if let Err(e) = Cli::try_parse_from(std::iter::once("solana-squared".to_string()).chain(words.clone())) {
            panic!("follow-network.sh runs `{}`, and this program says: {e}", words.join(" "));
        }
        seen.insert(words[0].clone());
    }
    assert_eq!(seen.into_iter().collect::<Vec<_>>(), ["follow", "watch"]);

    // --system mode produces multi-user.target + ProtectSystem=strict + ReadWritePaths.
    let sys_args = [&base_args[..base_args.len() - 1], &["--system", "--run-as", "keeper", "plan"]].concat();
    let (ok, said) = run(&sys_args, &[]);
    assert!(ok && said.contains("WantedBy=multi-user.target") && said.contains("User=keeper") && said.contains("ProtectSystem=strict"), "{said}");
}

/// The staging script deploys the four programs of a proof network at the addresses that `keygen` gave them, with the keys that `keygen` wrote: it reads the manifest
/// and the key files itself, here with a `solana` that writes down what it was told to deploy where. A key that is not the manifest's stops it before anything is deployed.
#[test]
fn the_staging_script_deploys_where_keygen_says() {
    use std::os::unix::fs::PermissionsExt as _;
    let dir = tempfile::tempdir().unwrap();
    let at = std::fs::canonicalize(dir.path()).unwrap();
    let made = generate_cluster_configs(&KeygenOptions { pool: false, custody: true, execution: L1ExecutionKind::in_room("open"), ..small(at.join("net-trial1")) }).unwrap();
    let (m, programs) = (&made.manifest, workshop().join("dsig-v2/crates"));
    let ours = |f: &str| programs.join("crossing-counter-sbf/artifacts").join(f).display().to_string();
    let verifier = programs.join("dsig-lastproof/artifacts/wired-9.so").display().to_string();
    let env = format!(
        "SOLANA_SQUARED_L1_RPC_URL=https://devnet.helius-rpc.com\nSOLANA_SQUARED_SBF_SO={}\nSOLANA_SQUARED_STAKE_SO={}\nSOLANA_SQUARED_TRAMPOLINE_SO={}\nSOLANA_SQUARED_LAST_PROOF_SO={verifier}\n",
        ours("vault_node.so"),
        ours("stake.so"),
        ours("trampoline.so")
    );
    std::fs::write(at.join("net-trial1/node.env"), env).unwrap();
    let [bin, funder, helius, deployed] = ["bin", "funder.json", "helius", "deployed"].map(|f| at.join(f));
    std::fs::create_dir(&bin).unwrap();
    // The key that deploys, as the list of 64 numbers that it is in its file, and the program.
    // It knows a program by the name of its key's file, and who may replace it. The buffer has to be there, for the next attempt. Whoever the cold key is of has signed `good`.
    let solana = r##"#!/bin/sh
id=; to=; for a; do case "$was" in --program-id) id="$a";; --new-upgrade-authority) to="$a";; --buffer) [ -s "$a" ] || exit 1;; -k) key="$a";; set-upgrade-authority|show) at="$a";; json) at="$a";; esac; was="$a"; last="$a"; done
case " $* " in
*" program deploy "*) [ -z "$FAILS" ] || exit 1; printf '%s %s\n' "$(tr -d '[] ' < "$id")" "$last" >> "$DEPLOYED"; echo funder > "$DEPLOYED.$(basename "$id" .json)";;
*" set-upgrade-authority "*) echo "$to" > "$DEPLOYED.$at";;
*" program show "*) [ -s "$DEPLOYED.$at" ] || { echo "Unable to find the account"; exit 1; }; printf '{"authority":"%s"}' "$(cat "$DEPLOYED.$at")";;
*" verify-offchain-signature "*) [ "$last" = good ];;
"  address "*|" address "*) basename "$key" .json;;
*) exit 1;;
esac
"##;
    std::fs::write(bin.join("solana"), solana).unwrap();
    std::fs::set_permissions(bin.join("solana"), std::fs::Permissions::from_mode(0o755)).unwrap();
    std::fs::write(&funder, "[]").unwrap();
    std::fs::write(&helius, "a-key").unwrap();
    let buffers = || std::fs::read_dir(at.join("net-trial1/buffers")).map_or(vec![], |d| d.map(|f| std::fs::read(f.unwrap().path()).unwrap()).collect::<Vec<_>>());
    let cold = Pubkey::new_from_array([5; 32]).to_string();
    let with = |more: &[(&str, &Path)]| {
        let args = ["--execute-stage", "--rev", "trial1", "--deploy-dir", at.to_str().unwrap(), "--funder-key", funder.to_str().unwrap(), "--solana-bin-dir", bin.to_str().unwrap(), "program"];
        stage(&args, &[&[("HELIUS_API_KEY_FILE", helius.as_path()), ("DEPLOYED", deployed.as_path()), ("SSQ_PROGRAM_AUTHORITY", Path::new(&cold)), ("SSQ_PROGRAM_AUTHORITY_PROOF", Path::new("good"))][..], more].concat())
    };
    let run = || with(&[]);
    let whose = |name: &str| std::fs::read_to_string(at.join(format!("deployed.{name}"))).unwrap_or_default();
    // Where the money is real, nothing is paid for until somebody has shown that they have the key that will replace the programs.
    for (more, why) in [([("SSQ_PROGRAM_AUTHORITY", Path::new(""))], "names nobody"), ([("SSQ_PROGRAM_AUTHORITY_PROOF", Path::new("bad"))], "nobody has shown")] {
        let (ok, said) = with(&more);
        assert!(!ok && said.contains(why) && !deployed.exists(), "{said}");
    }
    // An upload that broke off leaves its buffer's key, and the next goes on with the same one: another key would leave the program's rent behind in the first.
    let (ok, said) = with(&[("FAILS", Path::new("1"))]);
    let left = buffers();
    assert!(!ok && said.contains("goes on from there") && left.len() == 4, "{said}");
    let (ok, _) = with(&[("FAILS", Path::new("1"))]);
    assert!(!ok && buffers().iter().all(|b| left.contains(b)) && !deployed.exists());
    let (ok, said) = run();
    assert!(ok, "{said}");
    assert!(buffers().is_empty(), "a program that is up needs no buffer");
    for name in ["program", "stake", "trampoline", "decider"] {
        assert_eq!(whose(name).trim(), cold, "{name} is not the funder's any more");
        std::fs::remove_file(at.join(format!("deployed.{name}"))).unwrap();
    }
    let p = m.custody.as_ref().expect("a network that proofs settle has its custody programs");
    let want = [
        (m.program_id().unwrap(), "program", "vault_node.so"),
        (p.stake, "stake", "stake.so"),
        (m.trampoline_program_id().unwrap().unwrap(), "trampoline", "trampoline.so"),
        (p.decider, "decider", "wired-9.so"),
    ];
    let log = std::fs::read_to_string(&deployed).unwrap();
    let got: Vec<(Vec<u8>, &str)> = log.lines().map(|l| l.split_once(' ').unwrap()).map(|(key, so)| (key.split(',').map(|n| n.parse().unwrap()).collect(), so.rsplit('/').next().unwrap())).collect();
    assert_eq!(got.len(), want.len(), "{log}");
    for ((key, so), (id, name, file)) in got.iter().zip(want) {
        let seed = hex::decode(std::fs::read_to_string(made.keys_dir.join(format!("{name}.key"))).unwrap().trim()).unwrap();
        assert_eq!((&key[..32], &key[32..], *so), (&seed[..], &id[..], file), "{name}");
    }
    // A program whose address keygen was given has no key here, and is not deployed again.
    std::fs::remove_file(&deployed).unwrap();
    std::fs::remove_file(made.keys_dir.join("stake.key")).unwrap();
    let (ok, said) = run();
    let log = std::fs::read_to_string(&deployed).unwrap();
    ["program", "trampoline", "decider"].iter().for_each(|n| std::fs::remove_file(at.join(format!("deployed.{n}"))).unwrap());
    assert!(ok && said.contains("stake.so is another network's too") && log.lines().count() == 3 && !log.contains("stake.so"), "{said}\n{log}");
    std::fs::remove_file(&deployed).unwrap();
    std::fs::write(made.keys_dir.join("decider.key"), hex::encode([7u8; 32])).unwrap();
    let (ok, said) = run();
    assert!(!ok && said.contains("decider.key differs from network.toml") && !deployed.exists(), "{said}");
}

/// `upgrade` refuses mismatched vault programs, rooms, step-book roots, manifests, on-chain program sources,
/// same-rev targets, and missing confirmation flags; validates that the script's `SSQKEYED` WAL probe is
/// accepted bit-for-bit by real `Wal::read`; and orders producer hosts smallest-stake first.
#[test]
fn the_staging_script_upgrades_and_checks_keyed_wal_compatibility() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};
    let dir = tempfile::tempdir().unwrap();
    let at = std::fs::canonicalize(dir.path()).unwrap();
    let net_old = at.join("net-old");
    let made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: false,
        execution: L1ExecutionKind::in_room("open"),
        producers: vec![30, 25, 25, 20],
        seats: 5,
        ..small(net_old.clone())
    })
    .unwrap();
    symlink("net-old", at.join("net-fi")).unwrap();

    // Populate matching old and new release bundles (programs, rooms, verifier, root, floor, web, mock binaries).
    let make_bundle = |name: &str, bin_body: &str, web_html: &str| {
        let b = at.join(name);
        for rel in ["bin", "web", "programs", "artifacts/sem_vm/solana_squared_l1/open", "artifacts/sem_vm/verifier"] {
            std::fs::create_dir_all(b.join(rel)).unwrap();
        }
        std::fs::write(b.join("programs/solana_squared_sbf.so"), b"VAULT-V1").unwrap();
        std::fs::write(b.join("programs/trampoline.so"), b"TRAMP-V1").unwrap();
        std::fs::write(b.join("programs/dsig_solana_sbf.so"), b"NOTES-V1").unwrap();
        std::fs::write(b.join("artifacts/sem_vm/solana_squared_l1/open/header.txt"), b"room-v1\n").unwrap();
        std::fs::write(b.join("artifacts/sem_vm/verifier/v.bin"), b"ver-v1").unwrap();
        std::fs::write(b.join("artifacts/sem_vm/solana_squared_root.semstate"), b"root-v1").unwrap();
        std::fs::write(b.join("artifacts/zklean_floor.zlface"), b"floor-v1").unwrap();
        std::fs::write(b.join("web/index.html"), web_html).unwrap();
        let bin = b.join("bin/solana-squared");
        std::fs::write(&bin, bin_body).unwrap();
        std::fs::set_permissions(&bin, std::fs::Permissions::from_mode(0o755)).unwrap();
        b
    };

    let old_script = r#"#!/bin/sh
cmd="$1"; shift
case "$cmd" in
  --version) echo "solana-squared old-11111111" ;;
  manifest)
    while [ $# -gt 0 ]; do case "$1" in --manifest) m="$2"; shift 2;; --out) o="$2"; shift 2;; *) shift;; esac; done
    cp "$m" "$o" ;;
  wal)
    while [ $# -gt 0 ]; do case "$1" in --dir) d="$2"; shift 2;; *) shift;; esac; done
    if [ "${OLD_REJECT_KEYED:-0}" = 1 ] && head -c 8 "$d/node.wal" | grep -q '^SSQKEYED$'; then exit 1; fi ;;
  *) ;;
esac
"#;
    let new_script = r#"#!/bin/sh
cmd="$1"; shift
case "$cmd" in
  --version) echo "solana-squared new-22222222" ;;
  manifest)
    while [ $# -gt 0 ]; do case "$1" in --manifest) m="$2"; shift 2;; --out) o="$2"; shift 2;; *) shift;; esac; done
    cp "$m" "$o" ;;
  check)
    if [ "${NEW_WARN_SOURCES:-0}" = 1 ]; then
      echo "WARN the vault's program 1111 is built from the sources aaaa, and this program from bbbb"
    elif [ "${NEW_LOW_PURSE:-0}" = 1 ] && ! printf '%s' " $* " | grep -q ' --offline '; then
      echo "FAIL 1111 pays for this node's transactions and has 100000000 lamports: it needs 2000000000"
      if [ "${NEW_ALSO_FAIL:-0}" = 1 ]; then
        echo "FAIL another ledger than the network's"
      fi
      exit 1
    else
      echo "OK all checks passed"
    fi ;;
  wal)
    while [ $# -gt 0 ]; do case "$1" in --dir) d="$2"; shift 2;; *) shift;; esac; done
    if [ -n "${CAPTURE_PROBE_DIR:-}" ] && head -c 8 "$d/node.wal" | grep -q '^SSQKEYED$'; then
      mkdir -p "$CAPTURE_PROBE_DIR"
      cp "$d/node.wal" "$CAPTURE_PROBE_DIR/node.wal"
    fi ;;
  *) ;;
esac
"#;
    let old_b = make_bundle("bundle-old", old_script, "<html>v1</html>");
    let new_b = make_bundle("bundle-new", new_script, "<html>v2</html>");
    std::fs::create_dir_all(at.join("bin/old")).unwrap();
    std::fs::copy(old_b.join("bin/solana-squared"), at.join("bin/old/solana-squared")).unwrap();
    std::fs::set_permissions(at.join("bin/old/solana-squared"), std::fs::Permissions::from_mode(0o755)).unwrap();
    symlink("old", at.join("bin/current")).unwrap();
    std::fs::create_dir_all(at.join("web/old")).unwrap();
    std::fs::write(at.join("web/old/index.html"), "<html>v1</html>").unwrap();
    symlink("old", at.join("web/current")).unwrap();

    std::fs::write(
        net_old.join("node.env"),
        format!(
            "SSQ_VAULT=checks\nSSQ_CHECKS_SO={0}/programs/solana_squared_sbf.so\nDSIG_SOLANA_SBF_SO={0}/programs/dsig_solana_sbf.so\nSOLANA_SQUARED_TRAMPOLINE_SO={0}/programs/trampoline.so\nSSQ_L1_DIR={0}/artifacts/sem_vm/solana_squared_l1\nSSQ_FLOOR_DIR={0}/artifacts\nSOLANA_SQUARED_L1_RPC_URL=http://127.0.0.1:8899\n",
            old_b.display()
        ),
    )
    .unwrap();

    // Seed an unkeyed WAL for sequencer to trigger the script's pure-Python BLAKE3 SSQKEYED migration probe.
    let seq_wal_dir = RoleConfig::load(&made.sequencer).unwrap().wal_dir;
    std::fs::create_dir_all(&seq_wal_dir).unwrap();
    std::fs::write(seq_wal_dir.join("node.wal"), b"SSQW01unkeyed").unwrap();

    let run = |extra_args: &[&str], extra_env: &[(&str, &Path)]| {
        let mut args = vec!["--deploy-dir", at.to_str().unwrap(), "--bundle", new_b.to_str().unwrap()];
        args.extend_from_slice(extra_args);
        stage(&args, extra_env)
    };

    // 1. Safety gate: --execute-stage without --confirm-public-cutover refused.
    let (ok, said) = run(&["--rev", "new", "--execute-stage", "upgrade"], &[]);
    assert!(!ok && said.contains("--confirm-public-cutover"), "{said}");

    // 2. Same --rev as standing bin/current refused (protects rollback binary).
    let (ok, said) = run(&["--rev", "old", "--dry-run", "upgrade"], &[]);
    assert!(!ok && said.contains("matches standing bin/current (old)"), "{said}");

    // 3. Unkeyed-to-SSQKEYED migration probe: refused as NO WAY BACK and probe bytes accepted by REAL Wal::read!
    let probe_dir = at.join("captured-probe");
    let (ok, said) = run(
        &["--rev", "new", "--dry-run", "upgrade"],
        &[("OLD_REJECT_KEYED", Path::new("1")), ("CAPTURE_PROBE_DIR", &probe_dir)],
    );
    assert!(!ok && said.contains("NO WAY BACK") && said.contains("SSQKEYED"), "{said}");
    let (records, torn) = crate::wal::Wal::read(&probe_dir).expect("script's pure-Python BLAKE3 SSQKEYED probe must be accepted by real Wal::read");
    assert!(records.is_empty() && torn == 0, "expected clean empty keyed WAL header, got {records:?}, torn={torn}");

    // 3b. --allow-no-way-back allows proceeding in dry-run with explicit warning.
    let (ok, said) = run(
        &["--rev", "new", "--dry-run", "--allow-no-way-back", "upgrade"],
        &[("OLD_REJECT_KEYED", Path::new("1"))],
    );
    assert!(ok && said.contains("proceeding with --allow-no-way-back"), "{said}");

    // Replace sequencer WAL with the verified keyed header for the remaining compatibility checks.
    std::fs::copy(probe_dir.join("node.wal"), seq_wal_dir.join("node.wal")).unwrap();

    // 4. Vault program mismatch refused.
    std::fs::write(new_b.join("programs/solana_squared_sbf.so"), b"VAULT-V2").unwrap();
    let (ok, said) = run(&["--rev", "new", "--dry-run", "upgrade"], &[]);
    assert!(!ok && said.contains("vault program solana_squared_sbf.so differs"), "{said}");
    std::fs::write(new_b.join("programs/solana_squared_sbf.so"), b"VAULT-V1").unwrap();

    // 5. Room mismatch refused.
    std::fs::write(new_b.join("artifacts/sem_vm/solana_squared_l1/open/header.txt"), b"room-v2\n").unwrap();
    let (ok, said) = run(&["--rev", "new", "--dry-run", "upgrade"], &[]);
    assert!(!ok && said.contains("rooms differ"), "{said}");
    std::fs::write(new_b.join("artifacts/sem_vm/solana_squared_l1/open/header.txt"), b"room-v1\n").unwrap();

    // 6. Step book root mismatch refused.
    std::fs::write(new_b.join("artifacts/sem_vm/solana_squared_root.semstate"), b"root-v2").unwrap();
    let (ok, said) = run(&["--rev", "new", "--dry-run", "upgrade"], &[]);
    assert!(!ok && said.contains("step book root"), "{said}");
    std::fs::write(new_b.join("artifacts/sem_vm/solana_squared_root.semstate"), b"root-v1").unwrap();

    // 7. Manifest mismatch refused.
    let bad_manifest = at.join("bad-network.toml");
    let mut m_diff = made.manifest.clone();
    m_diff.lease_slots += 1;
    m_diff.save(&bad_manifest).unwrap();
    let (ok, said) = run(&["--rev", "new", "--dry-run", "--manifest", bad_manifest.to_str().unwrap(), "upgrade"], &[]);
    assert!(!ok && said.contains("manifest differs"), "{said}");

    // 8. On-chain vault program source warning refused.
    let (ok, said) = run(&["--rev", "new", "--dry-run", "upgrade"], &[("NEW_WARN_SOURCES", Path::new("1"))]);
    assert!(!ok && said.contains("vault program on Solana differs"), "{said}");

    // 8b. A used purse on an already-running node is warned (not refused), unless another FAIL accompanies it.
    let (ok, said) = run(&["--rev", "new", "--dry-run", "upgrade"], &[("NEW_LOW_PURSE", Path::new("1"))]);
    assert!(ok && said.contains("purse is below fresh-start threshold") && said.contains("DRY-RUN compatibility checks PASSED"), "{said}");
    let (ok, said) = run(&["--rev", "new", "--dry-run", "upgrade"], &[("NEW_LOW_PURSE", Path::new("1")), ("NEW_ALSO_FAIL", Path::new("1"))]);
    assert!(!ok && said.contains("check failed"), "{said}");

    // 9. Matching bundle passes dry-run and orders producer hosts smallest-stake first (30,25,25,20 -> host-3, host-2, host-1, host-0).
    let (ok, said) = run(&["--rev", "new", "--dry-run", "upgrade"], &[]);
    assert!(ok && said.contains("DRY-RUN compatibility checks PASSED"), "{said}");
    let pos = |label: &str| said.find(label).unwrap_or_else(|| panic!("missing {label} in:\n{said}"));
    assert!(pos("host-3 producer-host") < pos("host-2 producer-host") && pos("host-2 producer-host") < pos("host-1 producer-host") && pos("host-1 producer-host") < pos("host-0 producer-host") && pos("host-0 producer-host") < pos("prover-0 prover-host"), "{said}");
}


/// A network that proofs settle has the vault beside a verifier where it is asked for, with the keys of that vault's programs, and otherwise the vault that checks each proof
/// itself: its manifest has no custody that could not be opened.
#[test]
fn a_proof_network_has_the_vault_it_was_made_for() {
    let tmp = tempfile::tempdir().unwrap();
    let proofs = |dir: &str, custody| KeygenOptions { pool: false, custody, execution: L1ExecutionKind::in_room("open"), ..small(tmp.path().join(dir)) };
    let own = generate_cluster_configs(&proofs("own", false)).unwrap();
    assert!(own.manifest.custody.is_none() && own.manifest.proof_programs().is_none());
    assert!(crate::vault_program::note(&own.manifest).unwrap().contains("solana_squared_sbf.so"));
    crate::vault_program::circuits_named(&own.manifest).unwrap();
    let beside = generate_cluster_configs(&proofs("beside", true)).unwrap();
    let p = beside.manifest.proof_programs().expect("the programs beside the vault");
    for (name, id) in [("stake.key", p.stake), ("decider.key", p.decider)] {
        let seed: [u8; 32] = hex::decode(std::fs::read_to_string(beside.keys_dir.join(name)).unwrap().trim()).unwrap().try_into().unwrap();
        assert_eq!(ed25519_dalek::SigningKey::from_bytes(&seed).verifying_key().to_bytes(), id, "{name}");
    }
    assert!(crate::vault_program::note(&beside.manifest).is_none());
}

/// Every TCP client sees public messages and exactly one local secret. An old dealer has no new identity.
#[test]
fn flow_ceremony_over_tcp_installs_one_seat_and_reshares_with_a_dealer_absent() {
    use panzk_zkvm::solana_squared::flow_curve::FlowSeatSecret;
    use panzk_zkvm::solana_squared::flow_handover::ceremony::Public;
    let tmp = tempfile::tempdir().unwrap();
    let join = ["solana-squared", "flow-ceremony", "join", "--network", "net.toml", "--attempt", "test", "--relay", "127.0.0.1:7040"];
    Cli::try_parse_from(join.into_iter().chain(["--identity", "id", "--out-dir", "new"])).unwrap();
    Cli::try_parse_from(join.into_iter().chain(["--old-share", "old", "--previous", "public", "--pin", "digest", "--quorum", "0,1,3"])).unwrap();
    assert!(Cli::try_parse_from(join.into_iter().chain(["--old-share", "old"])).is_err());
    let invalid = KeygenOptions { committee_size: 65, ..small(tmp.path().join("invalid")) };
    assert!(generate_with_flow(&invalid, false, true).is_err());
    assert!(!invalid.out_dir.join("keys").exists());
    assert!(flow_ceremony::validate(27, &[], true).is_ok());
    assert!(flow_ceremony::validate(32, &[], true).is_ok());
    assert!(flow_ceremony::validate(128, &[], true).is_ok());
    assert!(flow_ceremony::validate(129, &[], true).is_err());
    let made = generate_with_flow(&small(tmp.path().join("net")), false, true).unwrap();
    assert!(made.manifest.genesis_pool.as_ref().unwrap().flow_key().unwrap().is_none());
    for i in 0..4 {
        assert!(!made.keys_dir.join(format!("committee-{i}.flow.key")).exists());
        assert!(RoleConfig::load(&made.committee[i]).unwrap().flow_secret_file.is_some());
    }
    let mut swapped = made.manifest.clone();
    swapped.members.swap(0, 1);
    let path = tmp.path().join("swapped.toml");
    swapped.save(&path).unwrap();
    let rejected = flow_ceremony::Action::Join {
        network: path, relay: "127.0.0.1:0".parse().unwrap(), attempt: "check".into(),
        identity: Some(made.keys_dir.join("committee-0.ed25519.key")), out_dir: Some(tmp.path().join("none")),
        previous: None, pin: None, quorum: vec![], old_share: None,
    };
    assert!(rejected.run().unwrap_err().contains("roster differs"));
    let dir = |round: usize, i: usize| tmp.path().join(format!("round-{round}-{i}"));
    let mut previous = None;
    for round in 0..2 {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let old = if round == 0 { vec![] } else { vec![0, 1, 3] };
        let actions = (0..4).map(|i| (false, i)).chain(old.iter().copied().map(|i| (true, i))).map(|(dealer, i)| {
            flow_ceremony::Action::Join {
                network: made.network.clone(), relay: addr, attempt: format!("attempt-{round}"),
                identity: (!dealer).then(|| made.keys_dir.join(format!("committee-{i}.ed25519.key"))),
                out_dir: (!dealer).then(|| dir(round, i)),
                previous: (round != 0).then(|| dir(0, 0).join("flow.public")),
                pin: (round != 0).then(|| fs::read_to_string(dir(0, 0).join("flow.digest")).unwrap()),
                quorum: old.iter().map(|&i| i as u16).collect(),
                old_share: dealer.then(|| dir(0, i).join(format!("keys/committee-{i}.flow.key"))),
            }
        }).collect::<Vec<_>>();
        std::thread::scope(|s| {
            let server = s.spawn(move || flow_ceremony::relay_once(listener, 4, old.len()));
            let clients = actions.into_iter().map(|action| s.spawn(move || action.run())).collect::<Vec<_>>();
            for client in clients { client.join().unwrap().unwrap(); }
            server.join().unwrap().unwrap();
        });
        let state = fs::read(dir(round, 0).join("flow.public")).unwrap();
        let pin = fs::read_to_string(dir(round, 0).join("flow.digest")).unwrap();
        let epoch = Public::from_bytes(crate::config::decode_hex_exact("pin", &pin).unwrap(), &state).unwrap();
        for i in 0..4 {
            let out = dir(round, i);
            assert_eq!(fs::read(out.join("flow.public")).unwrap(), state);
            assert_eq!(fs::read_dir(out.join("keys")).unwrap().count(), 1);
            let secret = FlowSeatSecret::from_bytes(&fs::read(out.join(format!("keys/committee-{i}.flow.key"))).unwrap()).unwrap();
            assert_eq!(secret.seat as usize, i);
            assert!(secret.is_of(epoch.key()));
            assert!(secret.share_prover(epoch.checks().first, epoch.checks().slots).unwrap().is_of(epoch.checks()));
            if round == 0 {
                let manifest = NetworkManifest::load(out.join("network.toml")).unwrap();
                let pool = manifest.genesis_pool.unwrap();
                assert_eq!(pool.flow_key().unwrap().as_ref(), Some(epoch.key()));
                assert_eq!(pool.flow_share_keys_hex.unwrap(), hex::encode(epoch.checks().to_bytes()));
            } else {
                assert_eq!(fs::read(out.join("flow.checks")).unwrap(), epoch.checks().to_bytes());
                assert_eq!(fs::read(out.join("flow.epoch")).unwrap(), epoch.key().to_bytes());
            }
        }
        if let Some(old) = previous.as_ref().map(|p: &Public| p.key()) {
            assert_eq!(epoch.key().b_agg, old.b_agg);
            assert_ne!(epoch.key().seat_pubkeys, old.seat_pubkeys);
        }
        previous = Some(epoch);
    }
}

/// Check every coalition against the raw vote, including equality at
/// two thirds. A count alone cannot distinguish the two triples with
/// weights 30+25+20 and 30+25+10.
#[test]
fn whoever_locks_by_stake_opens_the_sums_and_no_third_does() {
    use panzk_zkvm::solana_squared::flow_curve::FlowEpochKey;
    let check = |stakes: &[u64]| {
        let n = stakes.len();
        let total: u64 = stakes.iter().sum();
        let seats = flow_ceremony::seating_for(n, stakes).expect("an exact allocation");
        assert!(flow_ceremony::validate(n, stakes, true).is_ok());
        assert!(seats.strict_quorum(stakes, total));
        for mask in 0..1usize << n {
            let selected = (0..n).filter(|i| mask & (1 << i) != 0);
            let weight = selected.clone().map(|i| stakes[i]).sum::<u64>();
            let shares = selected.map(|i| seats.seats[i]).sum::<u32>();
            assert_eq!(shares >= seats.threshold, 3 * weight > 2 * total, "{stakes:?} {mask:b} {seats:?}");
        }
        seats
    };
    for stakes in [&[70, 5, 5, 5, 5, 5, 5][..], &[60, 10, 10, 10, 10], &[30, 25, 20, 15, 10],
                   &[40, 25, 20, 10, 5], &[30, 25, 25, 20], &[40, 30, 30], &[2, 1, 1, 1, 1]] {
        let allocation = check(stakes);
        assert_eq!(flow_ceremony::threshold(stakes.len(), stakes).is_some(), allocation.seats.iter().all(|&x| x == 1));
    }
    assert_eq!(flow_ceremony::threshold(4, &[]), Some(3));
    for bad in [vec![1, 2], vec![0, 1, 1, 1], vec![u64::MAX, 1, 1, 1]] {
        assert!(flow_ceremony::seating_for(4, &bad).is_none());
    }
    let tmp = tempfile::tempdir().unwrap();
    let of = |name: &str, producers: &[u64], pool, tickets| KeygenOptions { producers: producers.to_vec(), seats: 20, pool, tickets, ..small(tmp.path().join(name)) };
    let made = generate_cluster_configs(&of("public", &[30, 25, 20, 15, 10], true, 256)).unwrap().manifest;
    let key = FlowEpochKey::from_bytes(&hex::decode(made.genesis_pool.as_ref().unwrap().flow_epoch_key_hex.as_ref().unwrap()).unwrap()).unwrap();
    let allocation = check(&[30, 25, 20, 15, 10]);
    assert_eq!(key.threshold_weight, u64::from(allocation.threshold));
    assert_eq!(key.num_seats(), allocation.seats.iter().sum::<u32>() as usize);
    assert_eq!(crate::book::PoolEnv::of(&made).unwrap().unwrap().flow_seating, Some(allocation));
    assert_eq!(made.ticket_slab.as_ref().unwrap().roots_hex.len(), 5);
    let mut wrong = made;
    let mut changed = key;
    changed.threshold_weight -= 1;
    wrong.genesis_pool.as_mut().unwrap().flow_epoch_key_hex = Some(hex::encode(changed.to_bytes()));
    assert!(crate::book::PoolEnv::of(&wrong).is_err());
    let whale = [60, 10, 10, 10, 10];
    assert!(generate_cluster_configs(&of("pool", &whale, true, 0)).is_ok());
    assert!(generate_cluster_configs(&of("tickets", &whale, false, 256)).unwrap_err().contains("envelopes"));
    assert!(generate_cluster_configs(&of("neither", &whale, false, 0)).is_ok());
}

/// Flow ceremonies above 10 seats (`12 -> 16` over TCP and `27`/`32` unequal-stake local `Seating`)
/// install valid `FLOWSEC3` keys, prove slot shares against `FlowShareKeys`, and clear batches cleanly.
#[test]
fn flow_ceremony_scales_over_10_seats_and_unequal_stake_seating() {
    use panzk_zkvm::solana_squared::{
        flow_curve::{FlowOrderSpec, FlowSeatSecret, FlowSide, encrypt_flow_limit_order, flow_escrow_app_tag, reconstruct_excess_demand, sum_flow_batch},
        flow_handover::ceremony::{MAX_SEATS, Public},
        flow_keeper::{FlowPayee, flow_terms},
        flow_share_proof::verify_flow_share,
    };
    use dreggference_wire::pool5::DrgPool5Note;
    std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
        assert_eq!(MAX_SEATS, 128);
        let tmp = tempfile::tempdir().unwrap();

        // The former fixtures admitted some coalitions below two thirds.
        // Refuse them when the exact allocation exceeds the seat budget.
        // Then exercise both committee sizes with representable weights.
        let stakes_27: Vec<u64> = (0..27u64).map(|i| if i < 3 { 80 } else if i < 10 { 35 } else { 15 }).collect();
        assert!(flow_ceremony::seating_for(27, &stakes_27).is_none());
        let stakes_27: Vec<u64> = (0..27u64).map(|i| if i < 3 { 80 } else if i < 10 { 40 } else { 20 }).collect();
        let seating_27 = flow_ceremony::seating_for(27, &stakes_27).expect("27-member unequal-stake seating");
        assert!(seating_27.seats.iter().sum::<u32>() as usize <= MAX_SEATS);
        let total_27: u64 = stakes_27.iter().sum();
        assert!(seating_27.strict_quorum(&stakes_27, total_27));

        let stakes_32: Vec<u64> = (0..32u64).map(|i| if i < 4 { 70 } else if i < 12 { 30 } else { 12 }).collect();
        assert!(flow_ceremony::seating_for(32, &stakes_32).is_none());
        let stakes_32: Vec<u64> = (0..32u64).map(|i| if i < 4 { 72 } else if i < 12 { 36 } else { 12 }).collect();
        let seating_32 = flow_ceremony::seating_for(32, &stakes_32).expect("32-member unequal-stake seating");
        let total_32: u64 = stakes_32.iter().sum();
        assert!(seating_32.strict_quorum(&stakes_32, total_32));
        let keys_32_dir = tmp.path().join("keys-32");
        fs::create_dir_all(&keys_32_dir).unwrap();
        let members_32: Vec<_> = (0..32u8).map(|i| (SigningKey::from_bytes(&[i + 1; 32]), [i + 100; 32])).collect();
        let mut ctr = 0u8;
        let (key_hex, checks_hex) = flow_ceremony::local_with_seating(
            [0x32; 32],
            &members_32,
            &seating_32,
            &keys_32_dir,
            2,
            |_| { ctr = ctr.wrapping_add(1); Ok([ctr; 32]) },
        ).unwrap().expect("32-operator seated Flow key");
        let epoch_key = panzk_zkvm::solana_squared::flow_curve::FlowEpochKey::from_bytes(&hex::decode(key_hex).unwrap()).unwrap();
        let checks = panzk_zkvm::solana_squared::flow_share_proof::FlowShareKeys::from_bytes(&hex::decode(checks_hex).unwrap()).unwrap();
        let s_total = seating_32.seats.iter().sum::<u32>() as usize;
        assert_eq!((epoch_key.num_seats(), checks.keys.len()), (s_total, s_total));
        let venue = [0x99; 32];
        let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 55, limit_tick: 60 };
        let payee = FlowPayee { money_owner: [1; 32], goods_owner: [2; 32], salt: [3; 24] };
        let note = DrgPool5Note {
            amount: 55, owner_root: [4; 32], asset_id: [5; 32], salt: [6; 24],
            app_tag: flow_escrow_app_tag(&venue, &flow_terms(&spec, &payee), 1),
        };
        let (ct, _) = encrypt_flow_limit_order(&epoch_key, venue, spec, 1, note, payee, &[0x44; 32]).unwrap();
        let sum = sum_flow_batch(&[ct]);
        let need = epoch_key.threshold_weight as usize;
        let seats: Vec<_> = (0..32).flat_map(|i| {
            let bytes = zeroize::Zeroizing::new(fs::read(keys_32_dir.join(format!("committee-{i}.flow.key"))).unwrap());
            let group = crate::flow_member::decode(&bytes).unwrap();
            assert!(group.iter().map(|s| u32::from(s.seat)).eq(seating_32.of(i)));
            assert!(crate::flow_member::decode(&bytes[..bytes.len() - 1]).is_err());
            group
        }).collect();
        assert_eq!(seats.len(), s_total);
        let shares: Vec<_> = seats.iter().take(need).map(|sec| {
            let prover = sec.share_prover(0, 2).unwrap();
            let sh = sec.partial_decrypt_in_slot(&prover, &sum, 0).unwrap();
            let prf = sec.prove_share(&prover, &sum, &sh).unwrap();
            assert!(verify_flow_share(&checks, &sum, &sh, &prf));
            sh
        }).collect();
        assert_eq!(reconstruct_excess_demand(&epoch_key, &sum, 0, &shares).unwrap().buy_demand_by_tick[60], 55);

        // 2) Live TCP flow-ceremony over 12 seats (> 10, exercising 4 KiB verification receipts and dynamic MAX_FRAME)!
        let made_12 = generate_with_flow(
            &KeygenOptions { committee_size: 12, fault_bound: 3, max_seqs: 2, first_epoch: Some(2), ..small(tmp.path().join("net-12")) },
            false,
            true,
        ).unwrap();
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let out_12 = |i: usize| tmp.path().join(format!("tcp12-{i}"));
        let actions: Vec<_> = (0..12).map(|i| flow_ceremony::Action::Join {
            network: made_12.network.clone(),
            relay: addr,
            attempt: "tcp-12".into(),
            identity: Some(made_12.keys_dir.join(format!("committee-{i}.ed25519.key"))),
            out_dir: Some(out_12(i)),
            previous: None,
            pin: None,
            quorum: vec![],
            old_share: None,
        }).collect();
        std::thread::scope(|s| {
            let server = std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || flow_ceremony::relay_once(listener, 12, 0)).unwrap();
            let clients: Vec<_> = actions.into_iter().map(|a| std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, move || a.run()).unwrap()).collect();
            for c in clients { c.join().unwrap().unwrap(); }
            server.join().unwrap().unwrap();
        });
        let pin_12 = fs::read_to_string(out_12(0).join("flow.digest")).unwrap();
        let pub_12 = Public::from_bytes(
            crate::config::decode_hex_exact("pin", &pin_12).unwrap(),
            &fs::read(out_12(0).join("flow.public")).unwrap(),
        ).unwrap();
        assert_eq!((pub_12.key().num_seats(), pub_12.key().threshold_weight), (12, 9));
        let s0 = FlowSeatSecret::from_bytes(&fs::read(out_12(0).join("keys/committee-0.flow.key")).unwrap()).unwrap();
        assert!(s0.is_of(pub_12.key()) && s0.uses_predealt_hints());
    }).unwrap().join().unwrap();
}

/// Proof-settled multi-member `keygen` enables compact Lattice TIBE by default (0 `.reg` files,
/// `/network` advertises `tibeMasterPk.mpkHex` + `mpkDigest`, legacy `tickets` preserved), while
/// `--no-lattice-tibe` (`no_lattice_tibe: true`) cleanly restores legacy `.reg` `slot_keys`.
#[test]
fn proof_settled_keygen_defaults_to_lattice_tibe_and_honors_no_lattice_tibe() {
    let tmp = tempfile::tempdir().unwrap();
    let count_reg = |dir: &Path| -> usize {
        fn walk(p: &Path) -> usize {
            let Ok(rd) = fs::read_dir(p) else { return 0 };
            rd.flatten().map(|e| {
                let path = e.path();
                if path.is_dir() { walk(&path) }
                else { usize::from(path.extension().and_then(|s| s.to_str()) == Some("reg")) }
            }).sum()
        }
        walk(dir)
    };

    // 1. Default proof-settled multi-member network: Lattice TIBE ON, 0 `.reg` files, tickets preserved.
    let tibe_dir = tmp.path().join("proof-tibe-default");
    let tibe_opts = KeygenOptions {
        execution: L1ExecutionKind::in_room("open"),
        slot_orders: true,
        tickets: 4,
        pool: false,
        ..small(tibe_dir.clone())
    };
    assert!(tibe_opts.effective_lattice_tibe());
    let made = generate_cluster_configs(&tibe_opts).unwrap();
    assert!(made.manifest.tibe_master_pk.is_some(), "proof-settled multi-member keygen must enable tibe_master_pk by default");
    assert!(made.manifest.slot_keys.is_none(), "lattice TIBE must replace legacy .reg slot_keys");
    assert!(made.manifest.ticket_slab.is_some(), "legacy tickets must remain compatible");
    assert_eq!(count_reg(&tibe_dir), 0, "default proof-settled keygen must emit 0 .reg files");
    let net_json = made.manifest.as_named().unwrap();
    let cfg = made.manifest.tibe_master_pk.as_ref().unwrap();
    assert_eq!(net_json["tibe"]["unbounded"], true);
    assert_eq!(net_json["tibe"]["mpkDigest"], cfg.mpk_digest_hex);
    assert_eq!(net_json["tibeMasterPk"]["mpkDigest"], cfg.mpk_digest_hex);
    assert_eq!(net_json["tibeMasterPk"]["mpkHex"], cfg.mpk_hex);
    assert_eq!(net_json["tibeMasterPk"]["profile"], cfg.profile);
    assert!(net_json["tibeMasterPk"]["keySetBytes"].as_u64().unwrap() > 0);
    assert!(net_json["tibeMasterPk"]["overheadBytes"].as_u64().unwrap() > 0);
    assert!(net_json["tickets"].is_string());

    // 1b. Advertised `/network` `tibeMasterPk` executes offline `SSQTIBE1` `TibeSealJob` and reopens cleanly.
    {
        use panzk_zkvm::solana_squared::lattice_tibe::{
            Ciphertext, MasterPubKey, Mpk, RingCtx, TibeBatchId, TibeSealJob, order_aad, reopen_with_seed,
        };
        let mpk_bytes = hex::decode(net_json["tibeMasterPk"]["mpkHex"].as_str().unwrap()).unwrap();
        let mpk_digest: [u8; 32] = hex::decode(net_json["tibeMasterPk"]["mpkDigest"].as_str().unwrap()).unwrap().try_into().unwrap();
        let key = MasterPubKey::from_bytes(&mpk_bytes).unwrap();
        let ring = RingCtx::new(key.profile.params());
        let mpk = Mpk::new(&ring, key);
        let id = TibeBatchId { instance: made.manifest.vault_address().unwrap(), epoch: 0, seq: 1024, batch_id: [0x55; 32] }.to_identity_bytes();
        let payer = [0x88; 32];
        let aad = order_aad(0x8000_0007, &payer);
        let seed = [0x42; 32];
        let pt = b"default-keygen offline SSQTIBE1 payload";
        let job = TibeSealJob {
            mpk_bytes,
            expected_mpk_digest: mpk_digest,
            id_bytes: id.to_vec(),
            aad: aad.to_vec(),
            seed,
            plaintext: pt.to_vec(),
        };
        let ct_bytes = TibeSealJob::from_bytes(&job.to_bytes()).unwrap().execute().unwrap();
        let ct = Ciphertext::from_bytes(&mpk.key.profile.params(), &ct_bytes).unwrap();
        assert_eq!(reopen_with_seed(&ring, &mpk, &id, &ct, &aad, &seed).unwrap(), pt);
    }

    // 2. Explicit `--no-lattice-tibe` (`no_lattice_tibe: true`) restores legacy `.reg` slot_keys.
    let legacy_dir = tmp.path().join("proof-no-tibe");
    let legacy_opts = KeygenOptions {
        execution: L1ExecutionKind::in_room("open"),
        slot_orders: true,
        no_lattice_tibe: true,
        tickets: 4,
        pool: false,
        ..small(legacy_dir.clone())
    };
    assert!(!legacy_opts.effective_lattice_tibe());
    let legacy = generate_cluster_configs(&legacy_opts).unwrap();
    assert!(legacy.manifest.tibe_master_pk.is_none());
    assert!(legacy.manifest.slot_keys.is_some());
    assert!(legacy.manifest.ticket_slab.is_some());
    assert!(count_reg(&legacy_dir) > 0, "legacy --no-lattice-tibe with slot_orders emits .reg files");
    let legacy_json = legacy.manifest.as_named().unwrap();
    assert!(legacy_json["tibe"].is_null());
    assert!(legacy_json["tibeMasterPk"].is_null());
    assert!(legacy_json["sealers"].is_string());

    // 3. Single-member proof-settled network (`n - f < 2`) does not enable lattice TIBE.
    let single_dir = tmp.path().join("proof-single");
    let single = generate_cluster_configs(&KeygenOptions {
        committee_size: 1,
        fault_bound: 0,
        execution: L1ExecutionKind::in_room("open"),
        pool: false,
        ..small(single_dir)
    }).unwrap();
    assert!(single.manifest.tibe_master_pk.is_none());

    // 4. CLI flags `--no-lattice-tibe` and `--lattice-tibe` parse and conflict cleanly.
    assert!(Cli::try_parse_from(["solana-squared", "keygen", "--out-dir", "/tmp/x", "--no-lattice-tibe"]).is_ok());
    assert!(Cli::try_parse_from(["solana-squared", "keygen", "--out-dir", "/tmp/x", "--lattice-tibe", "--no-lattice-tibe"]).is_err());
    assert!(Cli::try_parse_from(["solana-squared", "localnet", "up", "--dir", "/tmp/x", "--no-lattice-tibe"]).is_ok());
    assert!(Cli::try_parse_from(["solana-squared", "localnet", "up", "--dir", "/tmp/x", "--lattice-tibe", "--no-lattice-tibe"]).is_err());
}


/// Non-interactive subset-activating public-board dealing over node gossip (`WireMsg::FlowBoardPost`)
/// and ZODA-published batch metadata (`PublicPart.flow_board`), surviving `f` offline seats and
/// resolving sealed `Relay` complaints without aborting.
#[test]
fn flow_public_board_subset_activation_over_gossip_and_zoda_tolerates_offline_seats() {
    std::thread::Builder::new().stack_size(64 << 20).spawn(|| {
        use crate::book::PublicPart;
        use panzk_zkvm::solana_squared::{
            flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order, flow_escrow_app_tag, reconstruct_excess_demand, sum_flow_batch},
            flow_handover::ceremony::{DisputeVerdict, Operator, Public},
            flow_keeper::{FlowPayee, flow_terms},
            flow_share_proof::verify_flow_share,
        };
        use dreggference_wire::pool5::DrgPool5Note;

        let tmp = tempfile::tempdir().unwrap();
        // 1) 12-seat committee (f = 3, t = 9): 3 seats (9, 10, 11) completely offline -> subset activates with 9!
        let made_12 = generate_with_flow(
            &KeygenOptions { committee_size: 12, fault_bound: 3, max_seqs: 2, first_epoch: Some(2), ..small(tmp.path().join("sub12")) },
            false,
            true,
        ).unwrap();
        let members_12: Vec<_> = (0..12).map(|i| {
            let sk = crate::config::load_ed25519_signing_key(made_12.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap();
            (sk, [0u8; 32])
        }).collect();
        let (pub_12, secrets_12, qual_12, active_12) = flow_ceremony::local_subset(
            made_12.manifest.vault_address().unwrap(),
            &[],
            3,
            &members_12,
            &[9, 10, 11],
            2,
            |label| Ok(*blake3::hash(label.as_bytes()).as_bytes()),
        ).unwrap();
        assert_eq!(qual_12.dealers, (0..9u16).collect::<Vec<_>>());
        assert_eq!(active_12, (0..9u16).collect::<Vec<_>>());
        assert!(secrets_12[9].is_none() && secrets_12[10].is_none() && secrets_12[11].is_none());
        let venue = [0x61; 32];
        let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 55, limit_tick: 48 };
        let payee = FlowPayee { money_owner: [5; 32], goods_owner: [6; 32], salt: [7; 24] };
        let note = DrgPool5Note {
            amount: 55, owner_root: [8; 32], asset_id: [9; 32], salt: [10; 24],
            app_tag: flow_escrow_app_tag(&venue, &flow_terms(&spec, &payee), 1),
        };
        let (ct, _) = encrypt_flow_limit_order(pub_12.key(), venue, spec, 1, note, payee, &[0x21; 32]).unwrap();
        let sum = sum_flow_batch(&[ct]);
        let shares: Vec<_> = (0..9).map(|i| {
            let s = secrets_12[i].as_ref().unwrap();
            let prover = s.share_prover(0, 2).unwrap();
            let sh = s.partial_decrypt_in_slot(&prover, &sum, 0).unwrap();
            let prf = s.prove_share(&prover, &sum, &sh).unwrap();
            assert!(verify_flow_share(pub_12.checks(), &sum, &sh, &prf));
            sh
        }).collect();
        assert_eq!(reconstruct_excess_demand(pub_12.key(), &sum, 0, &shares).unwrap().buy_demand_by_tick[48], 55);

        // 2) Full gossip (`WireMsg::FlowBoardPost`) + ZODA batch (`PublicPart.flow_board`) + `Action::Board` CLI
        //    on a 4-seat committee with seat 3 offline, plus a sealed Relay complaint resolved privately!
        let made_4 = generate_with_flow(&small(tmp.path().join("board4")), false, true).unwrap();
        let ops: Vec<Operator> = (0..4).map(|i| {
            let sk = crate::config::load_ed25519_signing_key(made_4.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap();
            Operator::new(sk, [0x40 + i as u8; 32])
        }).collect();
        let mut ex = flow_ceremony::BoardExchange::from_manifest(&made_4.manifest, "board-attempt-1", None).unwrap();
        for op in &ops {
            let msg = ex.gossip_msg(&op.registration());
            assert!(ex.admit_gossip(&msg).unwrap());
        }
        let plan = ex.plan(None).unwrap();
        // Seats 0, 1, 2 deal; seat 3 is offline!
        let d0 = plan.deal(0, &ops[0]).unwrap();
        let d1 = plan.deal(1, &ops[1]).unwrap();
        let d2 = plan.deal(2, &ops[2]).unwrap();
        for d in [&d0, &d1, &d2] {
            let msg = ex.gossip_msg(d);
            assert!(ex.admit_gossip(&msg).unwrap());
        }
        // Seat 1 posts a signed complaint against dealer 0 -> dealer 0 answers once sealed to 1's FLOWREG1 key ->
        // seat 1 verifies privately -> ResolvedSealed with ZERO share leakage!
        let d0_hash = plan.deal_digest(&d0).unwrap();
        let cmp = plan.complain(1, &ops[1], 0, d0_hash).unwrap();
        let ans = plan.answer_complaint(0, &ops[0], 1, &d0).unwrap();
        assert!(plan.verify_relay_answer(1, &ops[1], &d0, &ans).unwrap());
        assert!(ex.admit_gossip(&ex.gossip_msg(&cmp)).unwrap());
        assert!(ex.admit_gossip(&ex.gossip_msg(&ans)).unwrap());

        let (board, _) = ex.build_board(&plan, None).unwrap();
        let (qual, tr) = board.collect_qual().unwrap();
        assert_eq!(qual.dealers, vec![0, 1, 2]);
        assert_eq!(qual.verdicts, vec![DisputeVerdict::ResolvedSealed { dealer: 0, recipient: 1 }]);
        for i in 0..3 {
            let p = tr.receive(i as u16, &ops[i]).unwrap();
            assert!(ex.admit_gossip(&ex.gossip_msg(p.receipt())).unwrap());
        }
        // Carry all board posts inside ZODA-published batch metadata (`PublicPart.flow_board`), round-trip via JSON,
        // and verify an independent observer + `Action::Board` CLI converge on the exact same `Public` digest!
        let part = PublicPart { slot: 1, inbox: 0, deposits: vec![], items: vec![], prices: [1, 1, 1_000], flow_board: ex.to_zoda_board_hex(), ..PublicPart::default() };
        let restored = PublicPart::from_bytes(&part.to_bytes()).unwrap();
        let mut peer_ex = flow_ceremony::BoardExchange::from_manifest(&made_4.manifest, "board-attempt-1", None).unwrap();
        peer_ex.admit_zoda_board(&restored.flow_board).unwrap();
        let (pub_zoda, qual_zoda, active_zoda) = peer_ex.finalize(None).unwrap();
        assert_eq!((qual_zoda.dealers, active_zoda), (vec![0, 1, 2], vec![0, 1, 2]));

        let board_dir = tmp.path().join("board-files");
        fs::create_dir_all(&board_dir).unwrap();
        for (idx, post) in restored.flow_board.iter().enumerate() {
            fs::write(board_dir.join(format!("{idx:03}.post")), post.strict().unwrap()).unwrap();
        }
        let cli_out = tmp.path().join("board-cli-out");
        flow_ceremony::Action::Board {
            network: made_4.network.clone(),
            board_dir,
            attempt: "board-attempt-1".into(),
            out_dir: cli_out.clone(),
            identity: None,
            previous: None,
            pin: None,
        }.run().unwrap();
        let cli_pin = fs::read_to_string(cli_out.join("flow.digest")).unwrap();
        let cli_pub = Public::from_bytes(
            crate::config::decode_hex_exact("pin", &cli_pin).unwrap(),
            &fs::read(cli_out.join("flow.public")).unwrap(),
        ).unwrap();
        assert_eq!(cli_pub.digest(), pub_zoda.digest());

        // 3) Registration equivocation in BoardExchange is strictly order-independent and rejected!
        let sk0 = crate::config::load_ed25519_signing_key(made_4.keys_dir.join("committee-0.ed25519.key")).unwrap();
        let reg_a = Operator::new(sk0.clone(), [0xA1; 32]).registration();
        let reg_b = Operator::new(sk0, [0xB2; 32]).registration();
        assert_ne!(reg_a, reg_b);
        let mut ex_ab = flow_ceremony::BoardExchange::from_manifest(&made_4.manifest, "eq-reg", None).unwrap();
        let mut ex_ba = flow_ceremony::BoardExchange::from_manifest(&made_4.manifest, "eq-reg", None).unwrap();
        ex_ab.admit_bytes(&reg_a).unwrap();
        ex_ab.admit_bytes(&reg_b).unwrap();
        ex_ba.admit_bytes(&reg_b).unwrap();
        ex_ba.admit_bytes(&reg_a).unwrap();
        for op in &ops[1..] {
            ex_ab.admit_bytes(&op.registration()).unwrap();
            ex_ba.admit_bytes(&op.registration()).unwrap();
        }
        assert!(ex_ab.roster().err().unwrap().contains("equivocating"));
        assert!(ex_ba.roster().err().unwrap().contains("equivocating"));

        // 4) Duplicate / unexpected TCP route spam cannot DoS `relay_once_subset`!
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap();
        let relay_h = std::thread::spawn(move || {
            flow_ceremony::relay_once_subset(listener, 4, 0, 3, std::time::Duration::from_secs(2))
        });
        // Connect an unauthenticated spammer sending an invalid route, then duplicate route [0, 0] twice.
        let mut bad_route = std::net::TcpStream::connect(addr).unwrap();
        let _ = std::io::Write::write_all(&mut bad_route, &[9, 9]);
        // Now 3 honest peers connect on routes [0, 0], [0, 1], [0, 2]; plus a duplicate [0, 0] spammer!
        let mut peers: Vec<_> = (0..3u8).map(|i| {
            let mut s = std::net::TcpStream::connect(addr).unwrap();
            std::io::Write::write_all(&mut s, &[0, i]).unwrap();
            s
        }).collect();
        let mut dup_route = std::net::TcpStream::connect(addr).unwrap();
        let _ = std::io::Write::write_all(&mut dup_route, &[0, 0]);
        // Each honest peer sends a valid-length registration, deal, and receipt frame.
        let send_frame = |s: &mut std::net::TcpStream, data: &[u8]| {
            std::io::Write::write_all(s, &(data.len() as u32).to_le_bytes()).unwrap();
            std::io::Write::write_all(s, data).unwrap();
        };
        let read_frames = |s: &mut std::net::TcpStream, count: usize| {
            for _ in 0..count {
                let mut lb = [0u8; 4];
                std::io::Read::read_exact(s, &mut lb).unwrap();
                let mut buf = vec![0u8; u32::from_le_bytes(lb) as usize];
                std::io::Read::read_exact(s, &mut buf).unwrap();
            }
        };
        for p in &mut peers { send_frame(p, b"FLOWREG1_stub"); }
        for p in &mut peers { read_frames(p, 3); }
        for p in &mut peers { send_frame(p, b"FLOWDL01_stub"); }
        for p in &mut peers { read_frames(p, 3); }
        for p in &mut peers { send_frame(p, b"FLOWOK01_stub"); }
        for p in &mut peers { read_frames(p, 3); }
        relay_h.join().unwrap().unwrap();
    }).unwrap().join().unwrap();
}

/// The page's tests (`dreggference/web/scripts/shell-check.mjs`) show the site a network of the kind that is opened: producers, private notes, sealed orders, tickets, and
/// proofs with roots. What `GET /network` says of one is in `network.json`, and this holds it to what a node says: the same words, each of the same form, and the same yes and
/// no. With `SSQ_RECORD_NETWORK` set it is written anew.
#[test]
fn the_page_is_tested_on_a_network_that_a_node_tells_of() {
    use serde_json::Value;
    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("net");
    let args = [
        "solana-squared", "keygen", "--out-dir", out.to_str().unwrap(), "--producers", "30,25,25,20", "--seats", "5", "--slot-orders", "--ticket-bits", "12", "--tickets", "4096",
        "--trampoline-program-id", &Pubkey::new_from_array([0x7a; 32]).to_string(), "--no-lattice-tibe", "--max-seqs", "1",
    ];
    run_cli(Cli::try_parse_from(args).unwrap()).unwrap();
    let told = NetworkManifest::load(out.join("network.toml")).unwrap().as_named().unwrap();

    fn alike(at: &str, kept: &Value, told: &Value) {
        let hex = |s: &str| s.len() >= 64 && s.bytes().all(|c| c.is_ascii_hexdigit());
        match (kept, told) {
            (Value::Object(a), Value::Object(b)) => {
                assert_eq!(a.keys().collect::<Vec<_>>(), b.keys().collect::<Vec<_>>(), "{at}: with other words than network.json, which SSQ_RECORD_NETWORK=1 writes anew");
                a.iter().for_each(|(k, v)| alike(&format!("{at}.{k}"), v, &b[k]));
            }
            (Value::String(a), Value::String(b)) if hex(a) && hex(b) => assert_eq!(a.len(), b.len(), "{at}"),
            (Value::String(a), Value::String(b)) if [".settledBy", ".room", ".keeper"].iter().any(|k| at.ends_with(k)) => assert_eq!(a, b, "{at}"),
            (Value::String(_), Value::String(_)) | (Value::Array(_), Value::Array(_)) => {}
            _ => assert_eq!(kept, told, "{at}"),
        }
    }
    let file = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dreggference/web/scripts/network.json");
    if std::env::var_os("SSQ_RECORD_NETWORK").is_some() {
        fs::write(&file, format!("{told:#}\n")).unwrap();
    }
    let kept: Value = serde_json::from_str(&fs::read_to_string(&file).unwrap()).unwrap();
    alike("network", &kept, &told);
    // Proved reflex agents are settled by SovereignBook; native contracts remain omitted.
    assert_eq!((&told["settledBy"], told.get("agents"), told.get("contracts")), (&Value::from("proof"), Some(&Value::Bool(true)), None));
    assert!(told.get("agentShape").and_then(Value::as_str).is_some_and(|s| s.len() == 64));
    // These identify the installed program and its proof shape. Unlike
    // the keys freshly created by keygen, both are stable across networks.
    for field in ["agentBrainShape", "agentBrainPin"] {
        let id = told[field].as_str().expect("keygen must name the installed agent brain");
        assert_eq!(id.len(), 64, "{field}");
        assert_eq!(kept[field], told[field], "stale {field} in the recorded network");
    }
    assert!(told["agentBeacon"]["roots"].as_array().is_some_and(|r| !r.is_empty()));
    assert!(told["agentBeacon"]["holders"].as_array().is_some_and(|h| !h.is_empty()));
}

#[test]
fn every_network_has_a_directory_with_certifying_seats_a_gateway_and_a_priced_lease() {
    use oblivious_naming::toprf::ToprfSeat;
    // No flag says whether a network has one.
    assert!(Cli::try_parse_from(["solana-squared", "localnet", "up", "--dir", "net", "--directory"]).is_err());

    let tmp = tempfile::tempdir().unwrap();
    let out = tmp.path().join("net");
    let made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        max_seqs: 2,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(&out)
    })
    .unwrap();
    let m = &made.manifest;
    assert_eq!(NetworkManifest::load(&made.network).unwrap(), *m);

    let treasury_key = made.keys_dir.join("directory-treasury.key");
    assert!(treasury_key.is_file());
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        assert_eq!(fs::metadata(&treasury_key).unwrap().permissions().mode() & 0o777, 0o600);
    }
    let treasury = SigningKey::from_bytes(&load_secret_32(&treasury_key).unwrap()).verifying_key().to_bytes();
    let authority = m.authority_pubkey().unwrap();
    let payer = SigningKey::from_bytes(&load_secret_32(made.keys_dir.join("payer.key")).unwrap()).verifying_key().to_bytes();
    assert_ne!(treasury, authority);
    assert_ne!(treasury, payer);

    let lease = m.directory_lease.as_ref().expect("manifest directory_lease");
    assert_eq!(lease.treasury, treasury);
    assert!(lease.lamports >= 890_880, "lease price must clear Solana's 0-byte rent-exempt minimum");
    assert_eq!(lease.lamports, DIRECTORY_LEASE_LAMPORTS);
    assert_eq!(lease.slots, DIRECTORY_LEASE_SLOTS);
    assert_eq!(lease.grace_slots, DIRECTORY_LEASE_GRACE_SLOTS);
    assert_eq!(m.directory_epoch, DIRECTORY_EPOCH);

    let setup_path = made.keys_dir.join("directory/setup.json");
    let setup: crate::names::v2::Setup = serde_json::from_slice(&fs::read(&setup_path).unwrap()).unwrap();
    assert_eq!(setup.authority, authority);
    assert_eq!(setup.lease.as_ref(), Some(lease));
    assert_eq!(m.directory_toprf_key_commit_hex.as_deref(), Some(setup.toprf_key_commit.as_str()));
    let params = setup.committee().unwrap().expect("TOPRF params");
    assert!(params.certifies());
    assert_eq!((params.epoch(), params.threshold(), params.total_seats()), (DIRECTORY_EPOCH, 3, 4));
    assert_eq!(
        m.directory_receipt_roster_hex.as_deref(),
        Some(hex::encode(directory_receipt_roster(&params).unwrap()).as_str()),
    );

    for (i, cfg_path) in made.committee.iter().enumerate() {
        let cfg = RoleConfig::load(cfg_path).unwrap();
        let expected = made.keys_dir.join("directory").join(i.to_string()).join("names-v2");
        assert_eq!(cfg.directory_dir.as_ref(), Some(&expected));
        let mut seat_bytes = fs::read(expected.join("seat.bin")).unwrap();
        let seat = ToprfSeat::from_private(&params, &seat_bytes).expect("valid TOPRF seat");
        seat_bytes.fill(0);
        assert_eq!(usize::from(seat.seat_id()), i);
        assert!(expected.join("spent.bin").is_file());
        assert_eq!(fs::read(expected.join("committee.pin")).unwrap(), params.key_commit());
        assert_eq!(fs::read(expected.join("params.bin")).unwrap(), params.to_bytes());
    }
    let gw_dir = made.keys_dir.join("directory/gateway/names-v2");
    assert_eq!(RoleConfig::load(&made.light_client).unwrap().directory_dir.as_ref(), Some(&gw_dir));
    assert_eq!(RoleConfig::load(&made.sequencer).unwrap().directory_dir, None);
    let routes: Vec<String> = serde_json::from_slice(&fs::read(gw_dir.join("seats.json")).unwrap()).unwrap();
    assert_eq!(routes.len(), 4);
    for (i, r) in routes.iter().enumerate() {
        assert_eq!(r, &m.members[i].endpoint);
    }

    // Verify Env / assemble enforces all four manifest directory pins on Op::Configure.
    let mut env = crate::book::Env::new(m, None, &tmp.path().join("env")).unwrap();
    let state = crate::book::DeskState::genesis(&env, m).unwrap();
    let scope = crate::names::Names::scope(&env.inst);
    let auth_sk = crate::config::load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
    let try_configure = |env: &mut crate::book::Env, cand: crate::names::v2::Setup| -> Result<(), String> {
        let sig = hex::encode(auth_sk.sign(&cand.message(&scope)).to_bytes());
        let op = crate::names::v2::Op::Configure { setup: cand, signature: sig };
        let item = crate::wire::MempoolAction::Name { tx_hex: hex::encode(op.encode()) }.into();
        let public = crate::book::PublicPart { slot: 1, prices: [1, 1, 1_000], items: vec![item], ..Default::default() };
        let assembled = crate::book::assemble(env, &state, &public, &[], false)?;
        assembled.results[0].as_ref().map(|_| ()).map_err(Clone::clone)
    };
    // Wrong lease price refused.
    let mut bad_price = setup.clone();
    bad_price.lease.as_mut().unwrap().lamports = 100_000;
    assert!(try_configure(&mut env, bad_price).unwrap_err().contains("lease differs from manifest pin"));
    // Wrong treasury refused.
    let mut bad_treasury = setup.clone();
    bad_treasury.lease.as_mut().unwrap().treasury = [0x99; 32];
    assert!(try_configure(&mut env, bad_treasury).unwrap_err().contains("lease differs from manifest pin"));
    // Wrong committee commitment refused.
    let other_comm = oblivious_naming::toprf::ToprfCommitteeSetup::deal_deterministic(DIRECTORY_EPOCH, 2, 3, &[0xaa; 32]).unwrap();
    let mut bad_comm = setup.clone();
    bad_comm.toprf_key_commit = hex::encode(other_comm.public.key_commit());
    bad_comm.params = hex::encode(other_comm.public.to_bytes());
    assert!(try_configure(&mut env, bad_comm).unwrap_err().contains("TOPRF commitment differs from manifest pin"));
    // A committee of another epoch refused.
    let epoch2 = oblivious_naming::toprf::ToprfCommitteeSetup::deal_deterministic(DIRECTORY_EPOCH + 1, 3, 4, &[0xbb; 32]).unwrap();
    let mut bad_epoch = setup.clone();
    bad_epoch.toprf_key_commit = hex::encode(epoch2.public.key_commit());
    bad_epoch.params = hex::encode(epoch2.public.to_bytes());
    assert!(try_configure(&mut env, bad_epoch).unwrap_err().contains("differs from manifest pin"));
    // The genesis ledger has the account that all the pins make. A manifest that has lost or changed one of them starts no node.
    let lost: [fn(&mut NetworkManifest); 3] = [|m| m.directory_toprf_key_commit_hex = None, |m| m.directory_receipt_roster_hex = None, |m| m.directory_epoch += 1];
    for (i, lose) in lost.into_iter().enumerate() {
        let mut other = m.clone();
        lose(&mut other);
        let why = crate::book::Env::new(&other, None, &tmp.path().join(format!("env-lost-{i}"))).err().unwrap_or_else(|| panic!("pin {i} is not checked"));
        assert!(why.contains("genesis directory key or frame disagrees"), "pin {i}: {why}");
    }
    // Matching setup accepted.
    try_configure(&mut env, setup.clone()).unwrap();

    // One member shares a key with nobody. The directory is there, for names that ask no committee.
    let alone = generate_cluster_configs(&KeygenOptions {
        committee_size: 1,
        fault_bound: 0,
        pool: false,
        max_seqs: 2,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(tmp.path().join("one-seat"))
    })
    .unwrap()
    .manifest;
    assert!(alone.directory_toprf_key_commit_hex.is_none() && alone.directory_lease.is_none());
    let env = crate::book::Env::new(&alone, None, &tmp.path().join("env-alone")).unwrap();
    crate::book::DeskState::genesis(&env, &alone).unwrap();
}

/// A seat has a share for every set of others that could be missing, so a large network deals to its first members, and what it deals always goes into one transaction.
#[test]
fn a_large_committee_deals_directory_seats_that_a_transaction_has_room_for() {
    assert_eq!([(0, 0), (1, 0), (2, 0), (3, 0), (4, 1), (7, 2), (28, 9)].map(|(n, f)| directory_seats(n, f)),
        [None, None, Some((2, 2)), Some((3, 3)), Some((4, 3)), Some((6, 5)), Some((6, 5))]);
    let made = oblivious_naming::toprf::ToprfCommitteeSetup::deal_deterministic(1, 5, 6, &[7; 32]).unwrap();
    assert!(2 * made.public.to_bytes().len() < oblivious_naming::MAX_TX_BYTES);
}

#[test]
fn custody_from_pins_and_explicit_batch_circuit_pin_escape_item() {
    let base = L1ExecutionKind::in_room(ROOM);
    assert_eq!(custody_from_pins(None, None, base.clone()).unwrap(), (false, base.clone()));
    assert!(custody_from_pins(None, Some(&"0e".repeat(32)), base.clone()).unwrap_err().contains("SOLANA_SQUARED_BATCH_CIRCUIT"));
    let pin_hex = "19".repeat(32);
    let (custody, exec) = custody_from_pins(Some(&pin_hex), None, base.clone()).unwrap();
    assert!(custody);
    let pins = L1ExecutionKind::single("custody", [0x19; 32]);
    assert_eq!(exec, KeygenRoom::Pinned(pins.clone()));
    let tmp = tempfile::tempdir().unwrap();
    assert!(matches!(pin_execution(&exec), Ok((p, None)) if p == pins));
    assert!(pin_execution(&L1ExecutionKind::in_room("custody:01")).is_err());
    for room in ["custody", "custody-span"] {
        let o = KeygenOptions { custody: true, execution: L1ExecutionKind::in_room(room), ..small(tmp.path().join(room)) };
        assert_eq!(generate_cluster_configs(&o).unwrap_err(), format!("{room} needs a pinned batch circuit"));
        assert!(!o.out_dir.join("network.toml").exists() && !o.out_dir.join("keys").exists());
    }

    let batch_circuit = [0x19; 32];
    let made = generate_cluster_configs(&KeygenOptions {
        custody: true,
        batch_circuit: Some(batch_circuit),
        pool: false,
        max_seqs: 4,
        max_rounds: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        ..KeygenOptions::new(tmp.path().join("custody-net"))
    })
    .unwrap();
    let p = made.manifest.custody.as_ref().expect("custody programs");
    assert_eq!(p.batch_circuit, batch_circuit);
    let span = L1ExecutionKind::custody_span_of(&pin_hex).unwrap();
    assert_eq!(exec.clone().with_programs(false).unwrap(), exec);
    assert_eq!(exec.with_programs(true).unwrap(), KeygenRoom::Pinned(span.clone()));
    assert_eq!(base.clone().with_programs(true).unwrap(), base);
    assert!(span.custody_span() && !span.takes_roots() && span.tree().unwrap().is_some());
    assert!(matches!(pin_execution(&KeygenRoom::Pinned(span.clone())), Ok((p, None)) if p == span));
    // The proof of a span is over closings, which take in the orders of the pool and the markets, the moves of agents and the legs of programs.
    let pooled = generate_cluster_configs(&KeygenOptions {
        custody: true, batch_circuit: Some(batch_circuit), execution: KeygenRoom::Pinned(span.clone()),
        ..small(tmp.path().join("span"))
    }).unwrap();
    let network = NetworkManifest::load(&pooled.network).unwrap();
    assert_eq!(network.execution, span);
    assert!(network.genesis_pool.as_ref().unwrap().proved.is_some());
    assert!(network.genesis_markets.as_ref().unwrap().proof_shapes.is_some() && network.agent_shape().unwrap().is_some());
    assert!(network.contract_shapes_hex.is_some() && network.contract_ratchet_hex.is_some());
    crate::book::Env::new(&network, None, &tmp.path().join("reader")).unwrap();
    let digest = "07".repeat(32);
    for (room, root, tree) in [
        ("open", true, false), ("open", false, true), ("custody", true, false),
        ("custody", false, true), ("custody", true, true),
        ("custody-span", false, false), ("custody-span", true, false), ("custody-span", true, true),
    ] {
        let execution = L1ExecutionKind::L1ZkProof {
            room: format!("{room}:{digest}"),
            root: root.then(|| digest.clone()),
            tree: tree.then(|| digest.clone()),
            closing: None,
        };
        let why = execution.validate_pins().unwrap_err();
        let bad = NetworkManifest { execution: execution.clone(), ..made.manifest.clone() };
        let path = tmp.path().join("bad.toml");
        fs::write(&path, toml::to_string(&bad).unwrap()).unwrap();
        assert!(NetworkManifest::load(&path).unwrap_err().contains(&why), "{execution:?}");
        let o = KeygenOptions { execution: KeygenRoom::Pinned(execution), pool: false, ..small(tmp.path().join("partial")) };
        assert_eq!(generate_cluster_configs(&o).unwrap_err(), why);
        assert!(!o.out_dir.join("network.toml").exists() && !o.out_dir.join("keys").exists());
    }
    assert!(p.escape_verifier.is_some());
    assert_eq!(p.escape_circuit, crate::l1::way_out::escape_pins(&made.manifest).unwrap().circuit_id());
    crate::vault_program::circuits_named(&made.manifest).unwrap();
}
