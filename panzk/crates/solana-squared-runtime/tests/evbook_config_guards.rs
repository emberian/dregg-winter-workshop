// SPDX-License-Identifier: AGPL-3.0-or-later
//! Mutation-sweep killer tests for `config::chain_of` (E24a, E24b, E24c).
//! Verifies all three clauses of `config.rs:421`:
//!   - E24a: `root.is_none()` refused even when `tree` matches `keys.digest()`
//!   - E24b: `keys.digest() != expected` refused even when `root.is_some()`
//!   - E24c: `!supports(&keys, Engine::Sparse)` refused even when `root.is_some()` and `tree == keys.digest()`

use panzk_zkvm::solana_squared::step::fold::Keys;
use solana_squared_runtime::{
    cli::{KeygenOptions, generate_cluster_configs},
    config::{L1ExecutionKind, ProgramEntry},
    core::ROOMS_DIR,
};
use std::{fs, path::Path, process::Command};

fn verifier_dir() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier")
}

fn digest_hex(d: [u64; 4]) -> String {
    let mut b = [0u8; 32];
    for (dst, w) in b.chunks_exact_mut(8).zip(d) {
        dst.copy_from_slice(&w.to_le_bytes());
    }
    hex::encode(b)
}

fn counter_entry() -> ProgramEntry {
    let code = fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"
    ))
    .expect("emit panzk/crossing-counter-sbf");
    ProgramEntry {
        address_hex: hex::encode([0xc0; 32]),
        elf_hex: hex::encode(code),
    }
}

/// Kills E24a (root.is_none()) and E24b (keys.digest() != expected).
#[test]
fn e24a_e24b_chain_of_requires_root_and_matching_tree_digest() {
    let dir = tempfile::tempdir().unwrap();
    let mut m = generate_cluster_configs(&KeygenOptions {
        max_rounds: 1,
        max_seqs: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap()
    .manifest;
    m.programs = vec![counter_entry()];

    let keys = Keys::read(&verifier_dir()).expect("read 7-key verifier dir");
    let tree_hex = digest_hex(keys.digest());

    // E24a: matching tree digest + sparse key present, but root == None -> MUST fail!
    m.execution = L1ExecutionKind::L1ZkProof {
        room: format!("open:{}", hex::encode([7; 32])),
        root: None,
        tree: Some(tree_hex.clone()),
        closing: None,
    };
    assert_eq!(
        m.solana_chain().unwrap_err(),
        "the proof vault needs its registered sBPF evidence key",
        "E24a: root=None must be refused"
    );

    // E24b: root == Some + sparse key present, but tree digest mismatched -> MUST fail!
    m.execution = L1ExecutionKind::L1ZkProof {
        room: format!("open:{}", hex::encode([7; 32])),
        root: Some(hex::encode([9; 32])),
        tree: Some(hex::encode([1; 32])),
        closing: None,
    };
    assert_eq!(
        m.solana_chain().unwrap_err(),
        "the proof vault needs its registered sBPF evidence key",
        "E24b: wrong tree digest must be refused"
    );

    // Positive control: root == Some + matching tree digest + sparse key present -> MUST succeed!
    m.execution = L1ExecutionKind::L1ZkProof {
        room: format!("open:{}", hex::encode([7; 32])),
        root: Some(hex::encode([9; 32])),
        tree: Some(tree_hex),
        closing: None,
    };
    assert!(
        m.solana_chain().expect("valid root+tree+sparse must succeed").is_some(),
        "valid deployed program chain must load"
    );
}

/// Kills E24c (!supports(&keys, Engine::Sparse)) in an isolated child process with a
/// 6-key verifier directory (no `sbpf-evidence` descriptor), where `root.is_some()` and
/// `tree == keys.digest()` both match.
#[test]
fn e24c_chain_of_requires_sparse_evidence_key() {
    if std::env::var_os("E24C_CHILD").is_some() {
        let sem_vm = Path::new(&std::env::var_os(ROOMS_DIR).unwrap())
            .parent()
            .unwrap()
            .to_path_buf();
        let keys = Keys::read(&sem_vm.join("verifier")).expect("read 6-key verifier dir");
        let dir = tempfile::tempdir().unwrap();
        let mut m = generate_cluster_configs(&KeygenOptions {
            max_rounds: 1,
            max_seqs: 1,
            ticket_bits: 0,
            tickets: 0,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("net"))
        })
        .unwrap()
        .manifest;
        m.programs = vec![counter_entry()];
        m.execution = L1ExecutionKind::L1ZkProof {
            room: format!("open:{}", hex::encode([7; 32])),
            root: Some(hex::encode([9; 32])),
            tree: Some(digest_hex(keys.digest())),
            closing: None,
        };
        assert_eq!(
            m.solana_chain().unwrap_err(),
            "the proof vault needs its registered sBPF evidence key",
            "E24c: 6-key tree without sbpf-evidence must be refused"
        );
        return;
    }

    let tmp = tempfile::tempdir().unwrap();
    let fake_sem_vm = tmp.path().join("sem_vm");
    let fake_verifier = fake_sem_vm.join("verifier");
    fs::create_dir_all(&fake_verifier).unwrap();
    let real_vdir = verifier_dir();
    let real_sem_vm = real_vdir.parent().unwrap();
    // Symlink all sem_vm entries except `verifier` (so cpmm, root book, solana_squared_l1 all resolve).
    for entry in fs::read_dir(real_sem_vm).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == "verifier" {
            continue;
        }
        std::os::unix::fs::symlink(entry.path(), fake_sem_vm.join(&name)).unwrap();
    }
    // Symlink every verifier descriptor directory EXCEPT `sbpf-evidence` and `trjitt-evidence`.
    for entry in fs::read_dir(&real_vdir).unwrap() {
        let entry = entry.unwrap();
        let name = entry.file_name();
        if name == "sbpf-evidence" || name == "trjitt-evidence" {
            continue;
        }
        std::os::unix::fs::symlink(entry.path(), fake_verifier.join(&name)).unwrap();
    }
    let fake_l1 = fake_sem_vm.join("solana_squared_l1");
    let exe = std::env::current_exe().unwrap();
    let out = Command::new(exe)
        .args(["--exact", "e24c_chain_of_requires_sparse_evidence_key", "--nocapture"])
        .env("E24C_CHILD", "1")
        .env(ROOMS_DIR, &fake_l1)
        .output()
        .expect("spawn child test");
    assert!(
        out.status.success(),
        "E24c child failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("1 passed"),
        "E24c child must actually execute 1 test, got stdout:\n{stdout}"
    );
}
