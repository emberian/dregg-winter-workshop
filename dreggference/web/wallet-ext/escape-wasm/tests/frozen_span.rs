// SPDX-License-Identifier: AGPL-3.0-or-later
//! The unsigned file formats as read by the escape page's Wasm entry point.
//! Same simulated ledger and coded data as the wallet's certified input.
use dsig_solana_wire::bridge_vault as v;
use serde_json::{Value, json};
use solana2_escape::{Desk, frozen_reader as reader};
#[path = "../../wallet-wasm/tests/wallet/frozen_trace.rs"]
mod trace;
use trace::{ACCOUNT, frame};

fn call(request: Value, bytes: &[u8]) -> Result<Value, String> {
    Desk.call(&serde_json::to_vec(&request).unwrap(), bytes).map(|(v, _)| v)
}

fn end(seq: u64, ledger: &reader::Ledger, notes: &[u8]) -> Vec<u8> {
    let mut file = b"SSQEND01".to_vec();
    file.extend(seq.to_le_bytes());
    for part in [&ledger.to_snapshot_bytes()[..], notes] {
        file.extend((part.len() as u64).to_le_bytes());
        file.extend(part);
    }
    file
}

#[test]
fn frozen_files_distinguish_state_from_header_count() {
    let address = hex::encode(ACCOUNT);
    let replay = |bytes: &[u8]| call(json!({"replayZoda": {"accounts":[address]}}), bytes);
    for (exits, repeat) in [(true, false), (false, true)] {
        let (ledger, batches) = trace::trace([71; 32], exits, repeat);
        let mut bytes = vec![0; v::VAULT_V3_LEN];
        bytes[..8].copy_from_slice(v::VAULT_SEED);
        let mut v = v::VaultV3::from_bytes(&bytes).unwrap();
        v.frozen = true;
        v.batch_seq = 2;
        v.state_root = ledger.commitment()[..32].try_into().unwrap();
        v.consumed_seq = ledger.inbox;
        v.inbox_seq = ledger.inbox + 1;
        let vault = call(json!({"vaultV3": {}}), &v.to_bytes()).unwrap();
        assert_eq!(vault["seq"], 2);
        assert_eq!(vault["inbox"], ledger.inbox);
        let zoda = |n: usize| {
            let mut job = b"SSQZODA1".to_vec();
            job.extend(v.state_root);
            job.extend(v.consumed_seq.to_le_bytes());
            job.extend(ACCOUNT);
            job.extend(frame(&reader::Ledger::default().to_snapshot_bytes()));
            for (h, packet) in &batches[..n] {
                job.extend(h.to_bytes());
                job.extend(1u32.to_le_bytes());
                job.extend(frame(packet));
            }
            job
        };
        let page = replay(&zoda(9)).unwrap();
        assert_eq!(page["seq"], 9);
        assert_eq!(page["stateRootHex"], vault["stateRootHex"]);
        assert_eq!(page["inbox"], vault["inbox"]);
        let opening = &page["accounts"][0]["openingHex"];
        let parse = |inbox| call(json!({"parseOpening":{
            "openingHex":opening, "stateRootHex":vault["stateRootHex"], "inbox":inbox,
        }}), &[]);
        let parsed = parse(ledger.inbox).unwrap();
        assert_eq!(parsed["addressHex"], address);
        assert_eq!(parsed["lamports"], ledger.vault.to_string());
        assert!(parse(ledger.inbox - 1).is_err());

        let file = end(9, &ledger, &[]);
        assert_eq!(replay(&file).unwrap(), page);
        // The exact same snapshot can be labelled 2 or 9. Neither the root
        // nor the opening attests to that unsigned word.
        let relabelled = replay(&end(2, &ledger, &[])).unwrap();
        assert_eq!(relabelled["seq"], vault["seq"]);
        assert_eq!(relabelled["accounts"], page["accounts"]);
        assert_eq!(relabelled["stateRootHex"], page["stateRootHex"]);
        assert_eq!(relabelled["inbox"], page["inbox"]);
        let mut direct = vec![0; v::VAULT_SPACE];
        direct[..8].copy_from_slice(v::VAULT_SEED);
        direct[v::V_STATE..v::V_LAST_BATCH].copy_from_slice(&ledger.commitment());
        direct[v::V_SEQ..v::V_SEQ + 8].copy_from_slice(&9u64.to_le_bytes());
        direct[v::V_INBOX..v::V_INBOX + 8].copy_from_slice(&ledger.inbox.to_le_bytes());
        direct[v::V_FROZEN] = 1;
        let older = call(json!({"directVault": {}}), &direct).unwrap();
        for key in ["stateRootHex", "inbox", "seq"] { assert_eq!(older[key], page[key]); }

        for n in [2, 8, 10] { assert!(replay(&zoda(n)).is_err(), "prefix {n}, repeat={repeat}"); }
        for at in [8, 40] {
            let mut bad = zoda(9);
            bad[at] ^= 1;
            assert!(replay(&bad).is_err());
        }
        // Even a final header with the right state must continue this trail
        // on the same instance. No later header can catch a break here.
        for at in [0, v::HEADER_BYTES - 1] {
            let mut bad = zoda(9);
            bad[zoda(8).len() + at] ^= 1;
            assert!(replay(&bad).is_err());
        }
        let mut extra = file.clone();
        extra.push(0);
        assert!(replay(&extra).is_err());
        let mut bad = file;
        bad[32] ^= 1;
        assert!(replay(&bad).is_err());
        let notes = br#"{"seq":9,"epoch":7,"anchors":[],"leaves":[],"spent":[],"records":[]}"#;
        assert_eq!(replay(&end(9, &ledger, notes)).unwrap(), page);
        assert!(replay(&end(2, &ledger, notes)).is_err());
    }
}
