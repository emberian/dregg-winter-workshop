// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;

fn small(dir: PathBuf) -> KeygenOptions {
    KeygenOptions { max_seqs: 2, max_rounds: 1, ticket_bits: 1, ..KeygenOptions::new(dir) }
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
    for f in fs::read_dir(&made.keys_dir).unwrap() {
        assert_eq!(f.unwrap().metadata().unwrap().permissions().mode() & 0o777, 0o600);
    }

    // Keys are never written over.
    let before = fs::read(made.keys_dir.join("operator.key")).unwrap();
    assert!(generate_cluster_configs(&o).unwrap_err().contains("not written over"));
    assert_eq!(fs::read(made.keys_dir.join("operator.key")).unwrap(), before);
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

/// A vault that can be frozen begins with nothing that could not leave it.
#[test]
fn a_vault_that_winds_out_begins_without_a_pool() {
    let tmp = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions { execution: L1ExecutionKind::StepLedgerRun, ..small(tmp.path().join("net")) }).unwrap();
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
    let binary = dir.join("solana-squared");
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
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 1, execution: ExecutionArg::L1Proof.into(), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution else { panic!("{:?}", m.execution) };
    let digest = room.strip_prefix("open:").unwrap();
    let words: Vec<u64> = fs::read(dir.path().join("net").join(KEY_FILES[0])).unwrap().chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
    assert_eq!(hex::encode(sealed_key_digest(&words)), digest);

    let mut env = Env::new(&m, [1; 32], None, dir.path()).unwrap();
    let state = DeskState::genesis(&env, &m).unwrap();
    // To addresses that nobody has here, which is the kind of entry a small room has none of.
    let entries: Vec<Entry> = (0..64u8).map(|i| Entry { of: Deposit::value(1_000, solana_key(&[i + 1; 32])), brings: vec![] }).collect();
    let fits = (0..=64).take_while(|n| Draft::new(&mut env, &state, &entries[..*n]).is_ok()).count() - 1;
    println!("{fits} such deposits in a batch");
    assert!((1..64).contains(&fits), "{fits}");
    let why = Draft::new(&mut env, &state, &entries[..fits + 1]).err().unwrap();
    assert!(why.contains("no room left"), "{why}");
}
