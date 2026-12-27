// SPDX-License-Identifier: AGPL-3.0-or-later
//! Five-producer Samasika proof network (`stakes = [30, 25, 20, 15, 10]`) frozen after all five
//! producers and all network infrastructure stop, leaving only an external light client (`Follower`).
//!
//! Holders of:
//! 1. an Ed25519 account,
//! 2. a one-time key account,
//! 3. a private note (via recovery code), and
//! 4. an account inside a child ledger below (served by the follower's `GET /ledger/<outer>` with no
//!    `--below-state` snapshot file!)
//! each leave the frozen vault cleanly via `--from <follower>`, and every second try is refused.

use std::net::TcpListener;
use std::process::{Child, Command, Stdio};

use sha2::{Digest as _, Sha512};
use solana_squared_node::config::write_secret_0600;

use super::follow::Follower;
use super::*;

struct ChildProc(Child, PathBuf);

impl Drop for ChildProc {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
        if std::thread::panicking() {
            eprintln!("--- {}\n{}", self.1.display(), std::fs::read_to_string(&self.1).unwrap_or_default());
        }
    }
}

fn write_key_hex(dir: &Path, name: &str, bytes: &[u8; 32]) -> String {
    let path = dir.join(format!("{name}.key"));
    write_secret_0600(&path, &[0; 32]).unwrap();
    std::fs::write(&path, hex::encode(bytes)).unwrap();
    path.to_string_lossy().into_owned()
}

fn ledger_cmd(network: &Path, node: &str, args: &[&str]) -> String {
    let o = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
        .arg("ledger")
        .args(args)
        .args(["--network", network.to_str().unwrap(), "--node", node])
        .output()
        .unwrap();
    assert!(
        o.status.success(),
        "solana-squared ledger {args:?} failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr),
    );
    String::from_utf8_lossy(&o.stdout).trim().to_owned()
}

#[test]
fn five_producers_all_off_everyone_leaves_through_follower_alone() {
    let n = Net::with(|o| {
        o.two_gear = true;
        o.producers = vec![30, 25, 20, 15, 10];
        o.slot_len = 1;
        o.seats = 16;
        o.provers = 1;
        o.max_seqs = 32;
        o.ticket_bits = 0;
        o.tickets = 0;
        o.relays = Some(0);
        o.execution = L1ExecutionKind::in_room("open");
        o.lease_slots = solana_squared_node::cli::own_lease(&o.execution, &o.producers, o.slot_len);
        o.pool = true;
    });
    let prod_count = n
        .of
        .processes
        .iter()
        .filter(|p| p.name == "sequencer" || p.name.starts_with("producer-"))
        .count();
    assert_eq!(prod_count, 5, "expected 5 producers with stakes (30, 25, 20, 15, 10)");

    let dir = tempfile::tempdir().unwrap();
    let follower_dir = dir.path().join("follower");
    let f = Follower::of(&[&n.gateway], &follower_dir);
    let keys_dir = dir.path().join("keys");
    std::fs::create_dir_all(&keys_dir).unwrap();
    let network = n.of.dir.join("network.toml");

    // 1. Ed25519 account holder.
    let ed_signer = user(61);
    n.open_account(&ed_signer);
    let ed_acct = account_of(&ed_signer);
    n.deposit(&address_of(&ed_acct), 12_000_000);
    let ed_key_file = write_key_hex(&keys_dir, "ed", &ed_signer.to_bytes());

    // 2. Private note holder (deterministic recovery code matching wallet-wasm).
    let note_code = "010203-040506-070809-0a0b0c-0d0e0f-101112-131415-161718-191a1b-1c1d1e-1f20bd-90f9f0";
    let seed: [u8; 32] = std::array::from_fn(|i| i as u8 + 1);
    let secret = |label: &str| -> [u8; 32] {
        Sha512::new()
            .chain_update(b"solana2-wallet/v1/")
            .chain_update(label)
            .chain_update(seed)
            .finalize()[..32]
            .try_into()
            .unwrap()
    };
    let sk = secret("drgpool5-spend");
    let note_owner = Notes { sk, wallet: Wallet::from_seed(&secret("drgpool5-view"), &pool5_pk_prf(&sk)) };
    let funder = user(62);
    n.open_account(&funder);
    n.deposit(&address_of(&account_of(&funder)), 20_000_000);
    one_network::pays_into_notes(&n, &funder, &note_owner);

    // 3. One-time key account holder (also used to fund a child ledger below).
    let ot_key = write_key_hex(&keys_dir, "ot", &[71; 32]);
    let op_key = write_key_hex(&keys_dir, "child-op", &[72; 32]);
    let ot_addr = key_of(&unhex(&json!(ledger_cmd(&network, &n.gateway, &["open", "--key", &ot_key]))).try_into().unwrap());
    let op_addr = key_of(&unhex(&json!(ledger_cmd(&network, &n.gateway, &["open", "--key", &op_key]))).try_into().unwrap());
    n.deposit(&address_of(&ot_addr), 500_000_000);
    n.deposit(&address_of(&op_addr), 500_000_000);

    // 4. Child ledger below (`l2`) with `ot_key` holding 150_000_000 inside it.
    let l2 = ledger_cmd(&network, &n.gateway, &["new", "--key", &op_key]);
    let bind = {
        let s = TcpListener::bind("127.0.0.1:0").unwrap();
        s.local_addr().unwrap().to_string()
    };
    let child_log = dir.path().join("child-l2.log");
    let child_out = std::fs::File::create(&child_log).unwrap();
    let child_dir = dir.path().join("child-l2");
    let child_proc = ChildProc(
        Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args([
                "ledger", "serve",
                "--network", network.to_str().unwrap(),
                "--node", &n.gateway,
                "--in", &l2,
                "--key", &op_key,
                "--bind-addr", &bind,
                "--every", "1",
                "--dir", child_dir.to_str().unwrap(),
            ])
            .stdout(Stdio::from(child_out.try_clone().unwrap()))
            .stderr(Stdio::from(child_out))
            .spawn()
            .unwrap(),
        child_log,
    );
    let child_url = format!("http://{bind}");
    until("child ledger server to listen", || TcpStream::connect(&bind).ok());
    ledger_cmd(&network, &n.gateway, &["deposit", "--in", &l2, "--to", &child_url, "--key", &ot_key, "--lamports", "150000000"]);
    let ot_in_l2 = key_of(
        &unhex(&json!(ledger_cmd(&network, &n.gateway, &["open", "--key", &ot_key, "--in", &l2, "--to", &child_url])))
            .try_into()
            .unwrap(),
    );
    let ot_top_bal = n.shown(&ot_addr).lamports;
    assert_eq!(ot_top_bal, 350_000_000);
    // Child ledger operator is done submitting its batches and goes offline before final L1 settlement.
    drop(child_proc);

    // Wait for all batches to settle and for the Follower to sync batches, notes, and `GET /ledger/<l2>`.
    let (seq, _) = n.still();
    f.has(seq);
    until("follower to sync notes history", || (f.get("/status").unwrap()["notes_seq"] == seq).then_some(()));
    until("follower to sync child ledger /ledger/<l2>", || {
        let v = f.get(&format!("/ledger/{l2}")).ok()?;
        let accts = v["accounts"].as_array()?;
        accts.iter().find(|a| a["address"] == hex_of(&ot_in_l2) && num(&a["lamports"]) == 150_000_000).map(|_| ())
    });

    // Turn ALL 5 producers, provers, watchtower, light-client, and explorer OFF (keep only L1)!
    let all_names: Vec<String> = n.of.processes.iter().map(|p| p.name.clone()).collect();
    for name in &all_names {
        if name != "l1-server" && name != "l1" {
            let _ = n.of.kill(name);
        }
    }

    // Freeze the vault past lease + wind slots on L1; all four holders leave via the follower's manifest alone.
    let s = n.see();
    for _ in 0..2 {
        n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots + 1).unwrap();
    }
    n.pays("wind-out", &[]);
    until("follower to observe frozen vault", || (f.get("/status").unwrap()["vault"]["frozen"] == true).then_some(()));

    let f_manifest = follower_dir.join("network.toml").to_string_lossy().into_owned();
    let payer_file = n.file("keys/payer.key");
    let code_file = dir.path().join("recovery.code");
    write_secret_0600(&code_file, &[0; 32]).unwrap();
    std::fs::write(&code_file, note_code).unwrap();

    // Helper: fresh Solana destination with rent-exempt minimum.
    let fresh_dest = |tag: u8| -> ([u8; 32], String, u64) {
        let a = addr(&user(tag));
        n.l1.airdrop_rpc(&a, RENT).unwrap();
        let before = n.l1.balance(&a).unwrap();
        (a, Pubkey::new_from_array(a).to_string(), before)
    };

    // Escape 1: Ed25519 account leaves via Follower; second try refused.
    let (ed_to, ed_to_s, ed_pre) = fresh_dest(80);
    let ed_addr_s = Pubkey::new_from_array(address_of(&ed_acct)).to_string();
    let (ok, out) = n.tool(&[
        "escape", "--manifest", &f_manifest, "--payer-key", &payer_file,
        "--address", &ed_addr_s, "--to", &ed_to_s, "--signer-key", &ed_key_file, "--from", &f.url,
    ]);
    assert!(ok, "Ed25519 escape failed: {out}");
    assert_eq!(n.l1.balance(&ed_to).unwrap() - ed_pre, 12_000_000);
    let (ok2, out2) = n.tool(&[
        "escape", "--manifest", &f_manifest, "--payer-key", &payer_file,
        "--address", &ed_addr_s, "--to", &ed_to_s, "--signer-key", &ed_key_file, "--from", &f.url,
    ]);
    assert!(!ok2, "Ed25519 second try must fail: {out2}");
    assert_eq!(n.l1.balance(&ed_to).unwrap() - ed_pre, 12_000_000, "second try must not pay again");

    // Escape 2: One-time key account leaves via Follower; second try refused.
    let (ot_to, ot_to_s, ot_pre) = fresh_dest(81);
    let ot_addr_s = Pubkey::new_from_array(address_of(&ot_addr)).to_string();
    let (ok, out) = n.tool(&[
        "escape", "--manifest", &f_manifest, "--payer-key", &payer_file,
        "--address", &ot_addr_s, "--to", &ot_to_s, "--one-time-key", &ot_key, "--from", &f.url,
    ]);
    assert!(ok, "one-time key escape failed: {out}");
    assert_eq!(n.l1.balance(&ot_to).unwrap() - ot_pre, 350_000_000);
    let (ok2, out2) = n.tool(&[
        "escape", "--manifest", &f_manifest, "--payer-key", &payer_file,
        "--address", &ot_addr_s, "--to", &ot_to_s, "--one-time-key", &ot_key, "--from", &f.url,
    ]);
    assert!(!ok2, "one-time key second try must fail: {out2}");
    assert_eq!(n.l1.balance(&ot_to).unwrap() - ot_pre, 350_000_000, "second try must not pay again");

    // Escape 3: Private note leaves via Follower; second try refused.
    let (note_to, note_to_s, note_pre) = fresh_dest(82);
    let (ok, out) = n.tool(&[
        "escape", "--manifest", &f_manifest, "--payer-key", &payer_file,
        "--notes", "--recovery-code", code_file.to_str().unwrap(), "--to", &note_to_s, "--from", &f.url,
    ]);
    assert!(ok, "private note escape failed: {out}");
    assert_eq!(n.l1.balance(&note_to).unwrap() - note_pre, 9_000_000);
    let (ok2, out2) = n.tool(&[
        "escape", "--manifest", &f_manifest, "--payer-key", &payer_file,
        "--notes", "--recovery-code", code_file.to_str().unwrap(), "--to", &note_to_s, "--from", &f.url,
    ]);
    assert!(!ok2, "private note second try must fail: {out2}");
    assert_eq!(n.l1.balance(&note_to).unwrap() - note_pre, 9_000_000, "second try must not pay again");

    // Escape 4: Account inside child ledger `l2` leaves via Follower's `GET /ledger/<l2>` (NO `--below-state`!); second try refused.
    let (below_to, below_to_s, below_pre) = fresh_dest(83);
    let below_addr_s = hex_of(&ot_in_l2);
    let (ok, out) = n.tool(&[
        "escape", "--manifest", &f_manifest, "--payer-key", &payer_file,
        "--address", &below_addr_s, "--below", &l2, "--to", &below_to_s, "--one-time-key", &ot_key, "--from", &f.url,
    ]);
    assert!(ok, "child ledger below escape via follower GET /ledger/<l2> failed: {out}");
    assert_eq!(n.l1.balance(&below_to).unwrap() - below_pre, 150_000_000);
    let (ok2, out2) = n.tool(&[
        "escape", "--manifest", &f_manifest, "--payer-key", &payer_file,
        "--address", &below_addr_s, "--below", &l2, "--to", &below_to_s, "--one-time-key", &ot_key, "--from", &f.url,
    ]);
    assert!(!ok2, "child ledger below second try must fail: {out2}");
    assert_eq!(n.l1.balance(&below_to).unwrap() - below_pre, 150_000_000, "second try must not pay again");
}
