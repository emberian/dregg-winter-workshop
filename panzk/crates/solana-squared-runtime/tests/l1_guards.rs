// SPDX-License-Identifier: AGPL-3.0-or-later
//! L1 client and snapshot verification guards driven through public APIs:
//! - `journey::verify_snapshot` refuses duplicate or non-increasing signer indices on L1 read
//!   certificates (`l1_snapshot_proof::verify`), even when the distinct signers reach quorum.
//! - `VaultClient::settle_receipt` refuses a settlement frame whose reference slot leaves an
//!   unconsumed inbox entry at the exact overdue boundary `l1_ref_slot - posted_slot == lag_slots`,
//!   while accepting `l1_ref_slot - posted_slot == lag_slots - 1`.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::{SystemTime, UNIX_EPOCH};

use dsig_solana_wire::bridge_vault::{
    self as vault, InboxRecordV3, SettlePinV3, SettleStatementV3, VAULT_SEED, VAULT_SPACE, VaultV3,
    escape_vk_hash_v3, inbox_payload_hash_v3,
};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use ed25519_dalek::{Signer as _, SigningKey};
use serde_json::json;
use solana_address::Address as Pubkey;
use solana_keypair::Keypair;
use solana_squared_runtime::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_runtime::config::{L1ExecutionKind, RoleConfig, load_ed25519_signing_key};
use solana_squared_runtime::journey::verify_snapshot;
use solana_squared_runtime::l1::clean::{Frame, Programs};
use solana_squared_runtime::l1::{L1Account, L1Rpc, Unlanded, VaultClient};
use solana_transaction::versioned::VersionedTransaction;

const SYSVAR_CLOCK: Pubkey = Pubkey::from_str_const("SysvarC1ock11111111111111111111111111111111");

/// `l1_snapshot_proof::verify` (via public `journey::verify_snapshot`) must refuse both duplicate
/// signer indices (`[0, 0, 1, 2]`, which still has 3 distinct valid signers meeting quorum in a
/// 4-member roster) and out-of-order indices (`[1, 0, 2]`), while accepting strictly increasing
/// indices (`[0, 1, 2]`).
#[test]
fn snapshot_verify_refuses_duplicate_and_out_of_order_signer_indices() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        max_seqs: 4,
        max_rounds: 2,
        tickets: 0,
        ticket_bits: 0,
        pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &made.manifest;
    let handoff = m.handoff().unwrap();
    let members = m.member_pubkeys().unwrap();
    let keys: Vec<SigningKey> = (0..4)
        .map(|i| {
            let cfg = RoleConfig::load(&made.committee[i]).unwrap();
            load_ed25519_signing_key(cfg.secret_key_file.unwrap()).unwrap()
        })
        .collect();

    let mut vault_bytes = vec![0u8; VAULT_SPACE];
    vault_bytes[..VAULT_SEED.len()].copy_from_slice(VAULT_SEED);
    let minute = SystemTime::now().duration_since(UNIX_EPOCH).unwrap().as_secs() / 60;

    // Exact message digest signed by read witnesses (`l1_snapshot_proof::message`):
    // "SSQL1RD1" || keccak256(handoff || minute || len(vault) || vault || 0u8 || 0u8).
    let mut preimage = Vec::new();
    preimage.extend_from_slice(&handoff.to_bytes());
    preimage.extend_from_slice(&minute.to_le_bytes());
    preimage.extend_from_slice(&(vault_bytes.len() as u32).to_le_bytes());
    preimage.extend_from_slice(&vault_bytes);
    preimage.push(0); // 0 inbox rows
    preimage.push(0); // 0 outbox rows
    let mut msg = [0u8; 40];
    msg[..8].copy_from_slice(b"SSQL1RD1");
    msg[8..].copy_from_slice(&HostKeccak256.keccak256(&preimage));

    let make_snapshot = |signers: &[u8]| {
        let mut proof = Vec::new();
        proof.extend_from_slice(&minute.to_le_bytes());
        proof.push(4); // n = 4 members
        proof.push(signers.len() as u8); // k signers
        for pk in &members {
            proof.extend_from_slice(pk);
        }
        proof.push(0); // unweighted roster
        for &idx in signers {
            proof.push(idx);
            proof.extend_from_slice(&keys[idx as usize].sign(&msg).to_bytes());
        }
        json!({
            "vault_hex": hex::encode(&vault_bytes),
            "inbox": [],
            "records": [],
            "witness_hex": hex::encode(proof),
            "settled": 0,
            "from": 0,
            "light_hex": "",
        })
    };

    // 1. Duplicate signer index [0, 0, 1, 2]: k=4 <= n=4 and 3 distinct valid signers pass
    //    `certified`, so ONLY the strict ordering check rejects it.
    let dup = make_snapshot(&[0, 0, 1, 2]);
    let err_dup = verify_snapshot(&handoff, &dup).unwrap_err();
    assert!(
        err_dup.contains("no pinned quorum for the L1 snapshot"),
        "duplicate signer index must be refused: {err_dup}"
    );

    // 2. Out-of-order signer indices [1, 0, 2]: also 3 distinct valid signers; must be refused.
    let ooo = make_snapshot(&[1, 0, 2]);
    let err_ooo = verify_snapshot(&handoff, &ooo).unwrap_err();
    assert!(
        err_ooo.contains("no pinned quorum for the L1 snapshot"),
        "out-of-order signer indices must be refused: {err_ooo}"
    );

    // 3. Positive control: strictly increasing indices [0, 1, 2] succeed.
    let ok = make_snapshot(&[0, 1, 2]);
    assert_eq!(verify_snapshot(&handoff, &ok).unwrap(), (0, VAULT_SPACE, 0));
}

struct FakeCleanRpc {
    accounts: Mutex<HashMap<Pubkey, L1Account>>,
    submitted: Mutex<usize>,
}

impl FakeCleanRpc {
    fn new(map: HashMap<Pubkey, L1Account>) -> Self {
        Self { accounts: Mutex::new(map), submitted: Mutex::new(0) }
    }
    fn put(&self, k: Pubkey, a: L1Account) {
        self.accounts.lock().unwrap().insert(k, a);
    }
    fn submits(&self) -> usize {
        *self.submitted.lock().unwrap()
    }
}

impl L1Rpc for FakeCleanRpc {
    fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
        let m = self.accounts.lock().unwrap();
        Ok(keys.iter().map(|k| m.get(k).cloned()).collect())
    }
    fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
        let m = self.accounts.lock().unwrap();
        Ok(keys
            .iter()
            .map(|k| {
                m.get(k).cloned().map(|mut a| {
                    a.data.truncate(len);
                    a
                })
            })
            .collect())
    }
    fn owned(&self, _program: &Pubkey, _len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
        Ok(vec![])
    }
    fn rent_exempt_minimum(&self, _len: usize) -> Result<u64, String> {
        Ok(2_000_000)
    }
    fn latest_blockhash(&self) -> Result<solana_hash::Hash, String> {
        Ok(solana_hash::Hash::new_from_array([0x55; 32]))
    }
    fn submit(&self, _tx: &VersionedTransaction) -> Result<u64, Unlanded> {
        *self.submitted.lock().unwrap() += 1;
        Ok(123_456)
    }
}

/// `VaultClient::settle_receipt` must refuse a settlement whose `l1_ref_slot` sits at the exact
/// overdue boundary `l1_ref_slot - inbox[to].posted_slot == lag_slots`, while submitting cleanly
/// when `l1_ref_slot - inbox[to].posted_slot == lag_slots - 1`.
#[test]
fn clean_vault_settle_receipt_refuses_exact_overdue_inbox_boundary() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        committee_size: 4,
        fault_bound: 1,
        max_seqs: 4,
        max_rounds: 2,
        tickets: 0,
        ticket_bits: 0,
        pool: false,
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let decider = [0xD1; 32];
    let trampoline = [0xD2; 32];
    let stake = [0xD3; 32];
    let batch_circuit = [0xC1; 32];
    let escape_circuit = [0xC2; 32];
    made.manifest.execution = L1ExecutionKind::in_room(format!("direct:{}", hex::encode(batch_circuit)));
    made.manifest.trampoline_program_id_hex = hex::encode(trampoline);
    made.manifest.custody = Some(Programs {
        stake,
        decider,
        batch_circuit,
        batch_verifiers: vec![],
        escape_circuit,
        epoch_key_hash: [0; 32],
        force_window: 50,
        forced_fee: 0,
        seal_window_log2: 0,
        crossing: None,
        escape_verifier: None,
        allow_forced_public_tx: false,
    });
    let m = &made.manifest;
    let payer = Arc::new(Keypair::new_from_array([0x41; 32]));

    let program_id = m.program_id().unwrap();
    let authority = m.authority_pubkey().unwrap();
    let namespace = m.namespace().unwrap();
    let (vault_pk, bump) = Pubkey::find_program_address(
        &[VAULT_SEED, &authority, &namespace],
        &Pubkey::new_from_array(program_id),
    );
    let vault_addr = vault_pk.to_bytes();
    let vk_hash = SettlePinV3::new(
        &HostKeccak256,
        &vault_addr,
        &[(decider, batch_circuit)],
        (decider, batch_circuit),
    )
    .unwrap()
    .root;
    let escape_vk_hash = escape_vk_hash_v3(&HostKeccak256, &decider, &escape_circuit, &vault_addr);

    let pre_root = [0x11; 32];
    let post_root = [0x22; 32];
    let committee_root = [0x33; 32];
    let lag_slots = 10u64;
    let posted_slot = 100u64;
    let clock_slot = 120u64;

    let vault_v3 = VaultV3 {
        authority,
        namespace,
        decider_program: decider,
        trampoline_program: trampoline,
        vk_hash,
        escape_vk_hash,
        committee_root,
        epoch_enc_key_hash: [0; 32],
        state_root: pre_root,
        epoch: 0,
        batch_seq: 0,
        inbox_seq: 1, // 1 pending inbox entry at seq=0
        inbox_chain: [0x77; 32],
        consumed_seq: 0, // frame consumes 0 -> leaves seq=0 unconsumed (`to < total`)
        last_l1_ref_slot: 100,
        last_settle_slot: 100,
        lag_slots,
        force_window: 50,
        wind_slots: 200,
        sol_reserve: 1_000_000,
        bump,
        frozen: false,
        last_inbox_progress_slot: 100,
        allow_forced_public_tx: false,
        forced_fee: 0,
        seal_window_log2: 0,
    };

    let inbox_rec = InboxRecordV3 {
        seq: 0,
        posted_slot,
        mint: [0; 32],
        amount: 10_000,
        refund_to: [0x51; 32],
        l2_recipient: [0x52; 32],
        kind: vault::INBOX_KIND_DEPOSIT,
        decimals: 0,
        payload_hash: inbox_payload_hash_v3(&HostKeccak256, &[]),
        chain: [0x77; 32],
    };
    let inbox_pda = Pubkey::find_program_address(
        &[vault::INBOX_V3_SEED, &vault_addr, &0u64.to_le_bytes()],
        &Pubkey::new_from_array(program_id),
    )
    .0;

    let mut clock_data = vec![0u8; 40];
    clock_data[..8].copy_from_slice(&clock_slot.to_le_bytes());

    let mut accounts = HashMap::new();
    accounts.insert(
        vault_pk,
        L1Account {
            lamports: 100_000_000,
            owner: program_id,
            executable: false,
            data: vault_v3.to_bytes().to_vec(),
        },
    );
    accounts.insert(
        SYSVAR_CLOCK,
        L1Account { lamports: 1, owner: [0; 32], executable: false, data: clock_data },
    );
    accounts.insert(
        inbox_pda,
        L1Account {
            lamports: 2_000_000,
            owner: program_id,
            executable: false,
            data: inbox_rec.header_to_bytes().to_vec(),
        },
    );

    let rpc = Arc::new(FakeCleanRpc::new(accounts));
    let client = VaultClient::new(rpc.clone(), m, Some(payer), None).unwrap();

    let make_frame_and_receipt = |l1_ref_slot: u64, receipt_addr: [u8; 32]| -> Frame {
        let frame = Frame {
            batch: 0,
            rotation: None,
            statement: SettleStatementV3 {
                instance_id: vault_addr,
                pre_root,
                post_root,
                next_committee_or_enc_update: [0; 32],
                exits_merkle_root: vault::exit_v3_root(&HostKeccak256, &vault_addr, &[]),
                exits_count: 0,
                exits_sol_total: 0,
                proved_committee_root: committee_root,
                consumed_inbox_chain: [0; 32],
                consumed_to: 0,
                l1_ref_slot,
            },
        };
        // Receipt layout checked by `l1_clean::VaultClient::receipt` (448 bytes):
        // [0..8] status = 2 (verified), [8..40] batch circuit id, [40..136] verifier metadata
        // (zeroed), [136..392] 256-byte SettleStatementV3, [392..448] 56-byte zero guard.
        let mut rdata = vec![0u8; 448];
        rdata[..8].copy_from_slice(&2u64.to_le_bytes());
        rdata[8..40].copy_from_slice(&batch_circuit);
        rdata[136..392].copy_from_slice(&frame.bytes());
        rpc.put(
            Pubkey::new_from_array(receipt_addr),
            L1Account { lamports: 2_000_000, owner: decider, executable: false, data: rdata },
        );
        frame
    };

    // 1. Exact overdue boundary: l1_ref_slot (110) - posted_slot (100) == lag_slots (10): must refuse.
    let r_overdue = [0xE1; 32];
    let f_overdue = make_frame_and_receipt(posted_slot + lag_slots, r_overdue);
    let err = client.settle_receipt(r_overdue, &f_overdue).unwrap_err();
    assert!(
        err.contains("receipt leaves an overdue inbox entry"),
        "exact overdue boundary must be refused: {err}"
    );
    assert_eq!(rpc.submits(), 0);

    // 2. Positive control: l1_ref_slot (109) - posted_slot (100) == lag_slots - 1 (9): succeeds.
    let r_ok = [0xE2; 32];
    let f_ok = make_frame_and_receipt(posted_slot + lag_slots - 1, r_ok);
    client.settle_receipt(r_ok, &f_ok).unwrap();
    assert_eq!(rpc.submits(), 1);
}
