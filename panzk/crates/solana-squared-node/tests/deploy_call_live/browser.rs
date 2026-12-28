// SPDX-License-Identifier: AGPL-3.0-or-later
//! Drive one disposable embedded wallet. Its private key stays in Chromium.
//! Read the inbox before settlement can close it, then ask the same page to
//! show the account only after the independently observed vault has settled.
use super::*;
use base64::{Engine as _, engine::general_purpose::STANDARD as BASE64};
use dsig_solana_wire::bridge_vault as vault;
use serde_json::json;
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdout, Stdio};

pub(super) struct Page {
    child: Child,
    output: BufReader<ChildStdout>,
}

impl Drop for Page {
    fn drop(&mut self) {
        // EOF also releases a page waiting for permission to sign or read.
        drop(self.child.stdin.take());
        let _ = self.child.wait();
    }
}

impl Page {
    pub(super) fn open(web: &Path, m: &NetworkManifest, at: Address) -> (Self, Address) {
        let mut child = Command::new("node")
            .current_dir(web)
            .args(["scripts/queued-program-live.mjs", &m.light_client_url, &m.l1_rpc_url, &hex::encode(at)])
            .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn().unwrap();
        let output = BufReader::new(child.stdout.take().unwrap());
        let mut page = Self { child, output };
        let opened = page.receive();
        let key = opened["payer"].as_str().unwrap().parse::<Pubkey>().unwrap().to_bytes();
        (page, key)
    }

    fn receive(&mut self) -> Value {
        let mut line = String::new();
        if self.output.read_line(&mut line).unwrap() == 0 {
            panic!("Chromium rehearsal ended early: {}", self.child.wait().unwrap());
        }
        serde_json::from_str(&line).unwrap()
    }

    pub(super) fn post(&mut self, entry: u64, amount: u64, account: Address) -> Value {
        let request = json!({"entry": entry, "amount": amount, "account": hex::encode(account)});
        writeln!(self.child.stdin.as_mut().unwrap(), "{request}").unwrap();
        self.receive()
    }

    pub(super) fn read(mut self, key: &Root, head: &L1VaultSnapshot, expected: &Value) {
        // Vite treats stdin EOF as shutdown, even with a read in progress.
        writeln!(self.child.stdin.as_mut().unwrap(), "read").unwrap();
        let view = self.receive();
        assert!(self.child.wait().unwrap().success());
        assert_eq!(view["key_hex"], hex::encode(address_of(key)));
        let held = settled::program_account(&view, key, &head.state).expect("browser opening under settled vault root");
        assert_eq!(Some(held), settled::program_account(expected, key, &head.state));
        eprintln!("Chromium opening {} under {}: {}", view["key_hex"], hex::encode(&head.state), view);
    }
}

/// Bind the signature displayed by the page, the actual sendTransaction body,
/// the finalized transaction, and this index's still-live inbox record.
pub(super) fn check_transaction(l1: &SolanaRpcL1Client, sent: &Value, r: &l1::clean::Record) {
    let signature = sent["signature"].as_str().unwrap();
    let landed = l1.rpc.call("getTransaction", json!([signature, {
        "encoding": "base64", "commitment": "finalized", "maxSupportedTransactionVersion": 1
    }])).unwrap();
    assert_eq!(landed.pointer("/meta/err"), Some(&Value::Null));
    assert_eq!(landed["slot"], r.posted_slot);
    assert_eq!(landed["transaction"], json!([sent["wire"], "base64"]));
    let bytes = BASE64.decode(sent["wire"].as_str().unwrap()).unwrap();
    let tx = l1::decode_transaction(&bytes).unwrap();
    tx.verify_and_hash_message().unwrap();
    assert_eq!(tx.signatures.len(), 1);
    assert_eq!(tx.signatures[0].to_string(), signature);
    let keys = tx.message.static_account_keys();
    assert_eq!(keys[0].to_bytes(), r.refund);
    let [budget, post] = tx.message.instructions() else { panic!("expected budget and ENQUEUE") };
    let limit = solana_compute_budget_interface::ComputeBudgetInstruction::set_compute_unit_limit(1_400_000);
    assert_eq!(keys[budget.program_id_index as usize], limit.program_id);
    assert!(budget.accounts.is_empty());
    assert_eq!(budget.data, limit.data);
    let bridge = keys[post.program_id_index as usize];
    assert_eq!(bridge.to_bytes(), l1.program_id);
    let inbox = Pubkey::find_program_address(&[vault::INBOX_V3_SEED, &l1.vault_address, &r.seq.to_le_bytes()], &bridge).0;
    let metas: Vec<_> = post.accounts.iter().map(|i| keys[*i as usize].to_bytes()).collect();
    assert_eq!(metas, [r.refund, l1.vault_address, inbox.to_bytes(), SYSTEM]);
    assert_eq!(post.data, vault::encode_enqueue_v3(&SYSTEM, r.amount, &r.refund, &r.recipient,
        vault::INBOX_KIND_FORCED_PUBLIC_TX, 0, &r.payload));
    eprintln!("Chromium landed slot {} inbox link {}: {sent}", r.posted_slot, hex::encode(r.chain));
}
