// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local peer of dreggference/web/scripts/frozen-port.mjs. The browser
//! supplies the initial public accounts and then signs every transaction.
//! No listener or live RPC. Only the initial ledger contents are a fixture.
use super::*;
use std::io::{BufRead, Write};

fn hex(b: &[u8]) -> String { b.iter().map(|x| format!("{x:02x}")).collect() }
fn unhex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0);
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i+2], 16).unwrap()).collect()
}
fn answer(line: impl std::fmt::Display) {
    println!("\nPORT {line}");
    std::io::stdout().flush().unwrap();
}

#[test]
#[ignore = "interactive fixture for scripts/frozen-port.mjs, run with --ignored --exact --nocapture"]
fn withdraw_in_chromium() {
    let payer = Keypair::new_from_array([41; 32]).pubkey();
    let vault = Address::find_program_address(&[v::VAULT_SEED, payer.as_ref(), &[0x77; 32]], &VAULT_PROGRAM).0;
    answer(hex(vault.as_ref()));
    let mut input = std::io::stdin().lock().lines().map(Result::unwrap);
    let init = input.next().expect("expected browser account records");
    let args = init.split_whitespace().map(unhex).map(|x| <[u8; 32]>::try_from(x).unwrap()).collect::<Vec<_>>();
    let [circuit, fee_key, wallet, key, state, other, other_key] = args.as_slice() else { panic!("two port accounts required") };
    assert_ne!(wallet, other);
    let record = |k: &[u8; 32], vk: &[u8; 32]| [dg(k), dg(vk), [5, 1022, 0, 0], ZERO, dg(state), [1, HELD, 0, 0]];
    let records = [record(wallet, key), record(other, other_key)];
    // This vault has a genesis root, so its consumed inbox cursor is zero.
    let (root, opened) = registered_state_at(&records, [2; 4], 0);
    let mut n = Net::at_state_with_circuit((root, opened), *circuit);
    assert_eq!(vault, n.vault);
    let fee_payer = Address::new_from_array(*fee_key);
    assert_ne!(fee_payer, TO);
    n.svm.airdrop(&fee_payer, 1 << 36).unwrap();
    let before = (n.lamports(&TO), n.lamports(&vault), v::VaultV3::from_bytes(&n.data(&vault)).unwrap().sol_reserve);
    answer(format!("{} {} {}", hex(&root), hex(&n.opened[0]), hex(&n.opened[1])));
    let mut paid = false;
    for line in input {
        let (method, arg) = line.split_once(' ').unwrap_or((&line, ""));
        match method {
            "hash" => {
                n.svm.expire_blockhash();
                answer(n.svm.latest_blockhash());
            }
            "read" => {
                let key = arg.parse::<Address>().unwrap();
                match n.svm.get_account(&key) {
                    Some(a) => answer(format!("{} {} {}", a.owner, a.lamports, hex(&a.data))),
                    None => answer("missing"),
                }
            }
            "simulate" => {
                // The wallet can ask about support before signing anything. Only
                // simulate the single, intentionally incomplete instruction.
                let raw = unhex(arg);
                assert!(raw.len() <= 1232);
                let mut tx: Transaction = wincode::deserialize(&raw).unwrap();
                assert_eq!(wincode::serialize(&tx).unwrap(), raw);
                let [ix] = tx.message.instructions.as_slice() else { panic!("one probe") };
                assert_eq!(tx.message.account_keys[ix.program_id_index as usize], PROGRAM);
                assert_eq!(ix.data, [item::port::PORT]);
                tx.message.recent_blockhash = n.svm.latest_blockhash();
                let err = n.svm.clone().with_sigverify(false).simulate_transaction(tx).unwrap_err();
                let why = format!("{:?}", err.err);
                let code = why.split("Custom(").nth(1).and_then(|t| t.split(')').next()?.parse::<u32>().ok());
                answer(code.unwrap_or_else(|| panic!("unexpected simulation error {why}")));
            }
            "send" => {
                let raw = unhex(arg);
                assert!(raw.len() <= 1232);
                let tx: Transaction = wincode::deserialize(&raw).unwrap();
                assert_eq!(wincode::serialize(&tx).unwrap(), raw);
                assert_eq!(tx.signatures.len(), 1);
                assert_eq!(tx.message.account_keys[0], fee_payer);
                let sig = tx.signatures[0];
                let budget = Address::from_str_const("ComputeBudget111111111111111111111111111111");
                let ops: Vec<_> = tx.message.instructions.iter().filter_map(|ix| {
                    let program = tx.message.account_keys[ix.program_id_index as usize];
                    (program != budget).then(|| (program, ix.data[0]))
                }).collect();
                let was_frozen = v::VaultV3::from_bytes(&n.data(&vault)).unwrap().frozen;
                let meta = n.svm.send_transaction(tx).unwrap_or_else(|e| panic!("browser {ops:?}: {:?} {:?}", e.err, e.meta.logs));
                if !was_frozen {
                    assert_eq!(ops, [(VAULT_PROGRAM, v::OP_ENQUEUE), (VAULT_PROGRAM, v::OP_RECLAIM_UNCONSUMED_INBOX)]);
                    assert!(v::VaultV3::from_bytes(&n.data(&vault)).unwrap().frozen);
                }
                if ops.starts_with(&[(PROGRAM, item::port::PORT), (VAULT_PROGRAM, v::OP_ESCAPE_FROZEN)]) {
                    assert!(!paid && was_frozen);
                    paid = true;
                    println!("Browser issue and pay: {} bytes, {} CU", raw.len(), meta.compute_units_consumed);
                }
                answer(sig);
            }
            "done" => {
                assert!(paid);
                assert_eq!((n.lamports(&TO), n.lamports(&vault)), (before.0 + HELD, before.1 - HELD));
                let after = v::VaultV3::from_bytes(&n.data(&vault)).unwrap();
                assert!(after.frozen);
                assert_eq!((after.state_root, after.sol_reserve), (root, before.2 - HELD));
                assert_eq!(n.lamports(&EVE), 0);
                answer("paid");
                return;
            }
            _ => panic!("unexpected fixture command {method}"),
        }
    }
    panic!("Chromium did not finish the withdrawal");
}
