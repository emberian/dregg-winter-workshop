// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lock B stripped 23-opcode non-reentrant `vault_node.so` (`SolanaLift.Vault.NodeProgram`,
//! `artifacts/vault_node.so` or `LEAN_NODE_VAULT_SO`) tests across both direct-mapping and
//! copied-buffer LiteSVM layouts: exact 23-opcode manifest parity, refusal of all retired opcodes
//! (`HANDOFF 36`, `CLAIMS_*`, `CHECK_OPEN/WRITE/CRANK/AGAIN`, `Written`, `Consent`, `ESCAPE_UNMADE`,
//! `ESCAPE_BELOW`, self-CPI `TRAMPOLINE_OP 81`), strict `OPEN (32)` (`wind != 0 && execution != 0`),
//! and disjoint `SSQDEPST` vs `SSQULOG1` (`SEAL 84` + `DEPOSIT_CLOSE 66`) queues.
use super::*;
use dsig_solana_wire::wire::OP_INIT_VK;

/// The Rust program and Lean's 23-opcode `vault_node.so`.
pub fn both() -> Both {
    let mut b = Both::new();
    let so = std::env::var("LEAN_NODE_VAULT_SO")
        .unwrap_or_else(|_| format!("{}/artifacts/vault_node.so", env!("CARGO_MANIFEST_DIR")));
    b.lean_is(&std::fs::read(so).unwrap());
    b
}

/// Send an instruction to `program` on both Lean LiteSVM layouts (direct-mapping and copied-buffer)
/// and assert byte-identical accounts and return/error agreement.
pub fn send_lean(
    b: &mut Both,
    program: Address,
    before: &[Instruction],
    accounts: Vec<AccountMeta>,
    data: Vec<u8>,
    extra: &[&Keypair],
) -> Result<u64, Option<u64>> {
    let limit = Instruction {
        program_id: COMPUTE_BUDGET,
        accounts: vec![],
        data: [&[2u8][..], &1_400_000u32.to_le_bytes()].concat(),
    };
    let mut ixs = Vec::with_capacity(before.len() + 2);
    ixs.push(limit);
    ixs.extend_from_slice(before);
    let main_idx = ixs.len();
    ixs.push(Instruction { program_id: program, accounts: accounts.clone(), data });
    let payer = b.payer.insecure_clone();
    let mut signers: Vec<&Keypair> = vec![&payer];
    signers.extend_from_slice(extra);
    let run = |svm: &mut LiteSVM| {
        svm.expire_blockhash();
        svm.send_transaction(Transaction::new_signed_with_payer(
            &ixs,
            Some(&payer.pubkey()),
            &signers,
            svm.latest_blockhash(),
        ))
    };
    let (now, older) = (run(&mut b.lean), run(&mut b.older[1]));
    both_layouts("lean", &ixs[main_idx].data, &now, &older);
    for k in accounts.iter().map(|a| a.pubkey).chain([payer.pubkey(), b.vault]) {
        let [x, y] = [&b.lean, &b.older[1]].map(|svm| svm.get_account(&k).filter(|a| a.lamports != 0));
        assert!(x == y, "{k}: now {x:?}\nin the older layout {y:?}");
    }
    match now {
        Ok(m) => Ok(m.compute_units_consumed),
        Err(e) => {
            let log = e.meta.logs.join("\n");
            let prefix = format!("Program {program} failed: custom program error: 0x");
            let check = log
                .lines()
                .find(|l| l.contains(" failed: "))
                .and_then(|l| u64::from_str_radix(l.strip_prefix(&prefix)?, 16).ok()?.checked_sub(1));
            assert!(b.quiet || check.is_some() || !log.contains("ccess violation"), "a fault that is no check's: {log}");
            Err(check)
        }
    }
}

#[test]
fn vault_node_opcodes_match_wire_and_refuse_retired_opcodes() {
    let opcodes_path = format!("{}/artifacts/vault_node.opcodes", env!("CARGO_MANIFEST_DIR"));
    let emitted: Vec<u8> = std::fs::read_to_string(&opcodes_path)
        .unwrap_or_else(|e| panic!("missing {opcodes_path}: {e}"))
        .lines()
        .map(|l| l.parse().expect("an opcode a line"))
        .collect();
    assert_eq!(emitted.as_slice(), &v::VAULT_NODE_OPCODES);

    let mut b = both();
    let (me, existing_vault) = (b.payer.pubkey(), b.vault);
    // Every retired opcode MUST be rejected at dispatch (check 8) on both LiteSVM layouts.
    for retired in [
        OP_INIT_VK,
        v::HANDOFF,
        v::RUN_OPEN,
        v::CHECK_OPEN,
        v::CHECK_WRITE,
        v::CHECK_CRANK,
        v::CHECK_AGAIN,
        v::CLAIMS_OPEN,
        v::CLAIMS_ADMITTED,
        v::ESCAPE_CONSENT,
        v::ESCAPE_UNMADE,
        v::ESCAPE_BELOW,
        v::TRAMPOLINE_OP,
    ] {
        assert_eq!(
            send_lean(&mut b, PROGRAM, &[], vec![by(me), rw(existing_vault)], vec![retired], &[]),
            Err(Some(8)),
            "retired opcode {retired} must be rejected at dispatch"
        );
    }

    // Strict OPEN (32) teeth: `wind == 0` (check 508) and `execution == 0` (check 513) are refused.
    let ns = [0x91u8; 32];
    let vault = at(&[v::VAULT_SEED, me.as_ref(), &ns]);
    let bonds = Address::new_from_array([0x35; 32]);
    let mut tok = vec![0u8; dsig_solana_wire::crossing::TOKEN_LEN];
    tok[..32].copy_from_slice(&[0x31; 32]);
    tok[32..64].copy_from_slice(vault.as_ref());
    tok[108] = 1;
    b.put(bonds, Address::new_from_array(dsig_solana_wire::claim_run::TOKEN), 10_000_000, tok);
    let make_open = |wind: u64, execution: [u8; 32]| {
        let mut d = Vec::with_capacity(370);
        d.push(v::OPEN);
        d.extend_from_slice(&ns);
        d.extend_from_slice(&[0x31; 32]); // mint
        d.extend_from_slice(&[0u8; 50]); // state
        d.extend_from_slice(&[0u8; 116]); // committee / trampoline / roster
        d.extend_from_slice(&100u64.to_le_bytes()); // lease
        d.extend_from_slice(&100u64.to_le_bytes()); // unbond
        d.extend_from_slice(&50u64.to_le_bytes()); // min_bond
        d.extend_from_slice(&wind.to_le_bytes()); // wind
        d.extend_from_slice(&execution); // execution
        d.extend_from_slice(&100u64.to_le_bytes()); // window
        d.extend_from_slice(&[0u8; 43]); // mempool
        d.extend_from_slice(&100u64.to_le_bytes()); // genesis
        d.extend_from_slice(&1u64.to_le_bytes()); // slot_len
        d.extend_from_slice(&1u64.to_le_bytes()); // gap
        d
    };
    let accts = vec![by(me), rw(vault), ro(bonds), ro(SYSTEM)];
    assert_eq!(send_lean(&mut b, PROGRAM, &[], accts.clone(), make_open(0, [0x44; 32]), &[]), Err(Some(508)));
    assert_eq!(send_lean(&mut b, PROGRAM, &[], accts.clone(), make_open(200, [0u8; 32]), &[]), Err(Some(513)));
    send_lean(&mut b, PROGRAM, &[], accts, make_open(200, [0x44; 32]), &[]).unwrap();
}

#[test]
fn vault_node_unified_log_is_disjoint_from_crossing_queue() {
    let mut b = both();
    let me = b.payer.pubkey();
    let sender = Keypair::new_from_array([0x77; 32]);
    let ulog0 = at(&[v::ULOG_SEED, b.vault.as_ref(), &0u64.to_le_bytes()]);
    let commit = [0xABu8; 32];
    let env_bytes = vec![0x5Au8; 2_062];

    let seal_ix = |amt: u64, payload: &[u8]| {
        let mut d = Vec::with_capacity(73 + payload.len());
        d.push(v::SEAL);
        d.extend_from_slice(&amt.to_le_bytes());
        d.extend_from_slice(sender.pubkey().as_ref());
        d.extend_from_slice(&commit);
        d.extend_from_slice(payload);
        d
    };
    let accts = vec![
        by(me),
        rw(b.vault),
        rw(ulog0),
        ro(SYSTEM),
        AccountMeta::new_readonly(sender.pubkey(), true),
    ];
    // Non-zero lamports refused (`check 104`); oversized envelope refused (`check 100`).
    assert_eq!(send_lean(&mut b, PROGRAM, &[], accts.clone(), seal_ix(1, &env_bytes), &[&sender]), Err(Some(104)));
    assert_eq!(
        send_lean(&mut b, PROGRAM, &[], accts.clone(), seal_ix(0, &vec![0u8; dsig_solana_wire::sealed::MAX_DIRECT_SEAL_ENVELOPE + 1]), &[&sender]),
        Err(Some(100))
    );
    // Zero-lamport 2,062 B single-tx `SEAL (84)` lands in `SSQULOG1[0]` without touching `V_DEPOSITS` or `V_CHAIN`!
    send_lean(&mut b, PROGRAM, &[], accts, seal_ix(0, &env_bytes), &[&sender]).unwrap();
    let vdata = b.lean.get_account(&b.vault).unwrap().data;
    assert_eq!(word(&vdata, v::V_DEPOSITS), 0);
    assert_eq!(&vdata[v::V_CHAIN..v::V_CHAIN + 32], &[0u8; 32]);
    assert_eq!(word(&vdata, v::V_LOG_SEQ), 1);
    assert_eq!(
        &vdata[v::V_INPUTS_CHAIN..v::V_INPUTS_CHAIN + 32],
        &v::seal_log_link(&H, &[0u8; 32], 0, 0, sender.pubkey().as_array(), sender.pubkey().as_array(), &commit)
    );

    // `DEPOSIT_CLOSE (66)` refuses unconsumed `SSQULOG1[0]` (`V_CONSUMED_LOG_SEQ == 0`), then refunds rent once consumed.
    let close_accts = vec![ro(b.vault), rw(ulog0), rw(me)];
    assert!(send_lean(&mut b, PROGRAM, &[], close_accts.clone(), vec![v::DEPOSIT_CLOSE], &[]).is_err());
    b.vault_put(v::V_CONSUMED_LOG_SEQ, &1u64.to_le_bytes());
    send_lean(&mut b, PROGRAM, &[], close_accts, vec![v::DEPOSIT_CLOSE], &[]).unwrap();
    assert!(b.lean.get_account(&ulog0).is_none());
}
