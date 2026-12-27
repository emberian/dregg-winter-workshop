// SPDX-License-Identifier: AGPL-3.0-or-later
//! Vault program security boundary tests beside Lean (`SolanaLift.Vault`):
//! - `vault_of` rejects non-program-owned accounts impersonating a vault even on read-only vault handlers (`DEPOSIT_CLOSE`).
//! - `signatures` rejects a spoofed non-sysvar account masquerading as `Sysvar1nstructions`.
//! - `certified` rejects a forged committee member list whose `members_root` does not match the vault's roster.
//! - `deposit_close` refuses closing an unconsumed deposit at the exact boundary `D_INDEX == V_INBOX`.
//! - `CHECK_FLOWS` refuses a check account whose phase is not `DONE`.

use super::life::*;
use super::*;
use dsig_solana_wire::bridge_vault::*;

/// Serialize a minimal two-instruction Solana `Sysvar1nstructions` account buffer:
/// instruction 0 is `program_id` with `ix_data`, instruction 1 is a placeholder for the current
/// vault call (`PROGRAM`), and `current_ix_idx` is 1.
fn fake_instructions_sysvar(program_id: &Address, ix_data: &[u8]) -> Vec<u8> {
    // Layout: [num_ix: u16][off_0: u16][off_1: u16] then each serialized instruction:
    // [num_accounts: u16][program_id: 32][data_len: u16][data...], ending with [current_ix: u16].
    let off0: u16 = 2 + 2 * 2;
    let ix0_len: u16 = 2 + 32 + 2 + ix_data.len() as u16;
    let off1: u16 = off0 + ix0_len;
    let mut buf = Vec::new();
    buf.extend_from_slice(&2u16.to_le_bytes());
    buf.extend_from_slice(&off0.to_le_bytes());
    buf.extend_from_slice(&off1.to_le_bytes());
    // Instruction 0: forged Ed25519 precompile payload.
    buf.extend_from_slice(&0u16.to_le_bytes());
    buf.extend_from_slice(program_id.as_ref());
    buf.extend_from_slice(&(ix_data.len() as u16).to_le_bytes());
    buf.extend_from_slice(ix_data);
    // Instruction 1: current vault instruction.
    buf.extend_from_slice(&0u16.to_le_bytes());
    buf.extend_from_slice(PROGRAM.as_ref());
    buf.extend_from_slice(&0u16.to_le_bytes());
    // Current instruction index = 1.
    buf.extend_from_slice(&1u16.to_le_bytes());
    buf
}

/// Build an Ed25519SigVerify precompile payload claiming `signers` signed `msg` with all-zero
/// dummy signatures (which would fail the real precompile, so acceptance proves the sysvar was
/// spoofed without running Ed25519SigVerify).
fn forged_ed25519_payload(signers: &[Address], msg: &[u8]) -> Vec<u8> {
    let n = signers.len();
    let head = 2 + 14 * n;
    let sig_off = head;
    let key_off = sig_off + 64 * n;
    let msg_off = key_off + 32 * n;
    let mut d = Vec::with_capacity(msg_off + msg.len());
    d.push(n as u8);
    d.push(0);
    for i in 0..n {
        let s = (sig_off + 64 * i) as u16;
        let k = (key_off + 32 * i) as u16;
        let m = msg_off as u16;
        let ml = msg.len() as u16;
        for w in [s, u16::MAX, k, u16::MAX, m, ml, u16::MAX] {
            d.extend_from_slice(&w.to_le_bytes());
        }
    }
    d.resize(key_off, 0);
    for pk in signers {
        d.extend_from_slice(pk.as_ref());
    }
    d.extend_from_slice(msg);
    d
}

/// `vault_of` must refuse a spoofed `SYSTEM`-owned account carrying valid `VAULT_SPACE` / `VAULT_SEED`
/// bytes even on `DEPOSIT_CLOSE`, where the vault account is only read and never debited or written.
#[test]
fn deposit_close_refuses_non_program_owned_vault_and_exact_inbox_boundary() {
    // Part 1: exact `D_INDEX == V_INBOX` boundary on a real vault.
    let mut b = opened(&Terms::new());
    deposit(&mut b, 5_000_000, who(1), None).unwrap();
    deposit(&mut b, 3_000_000, who(2), None).unwrap();
    // Mark only index 0 consumed (`V_INBOX == 1`, set via `vault_put` to isolate the inbox boundary);
    // index 1 sits right on the boundary `D_INDEX == V_INBOX`.
    b.vault_put(V_INBOX, &1u64.to_le_bytes());

    let rec0 = sealed::entry(&b, 0);
    let rec1 = sealed::entry(&b, 1);
    let (v_addr, payer_pk) = (b.vault, b.payer.pubkey());
    let close_ix = |rec: Address| vec![ro(v_addr), rw(rec), rw(payer_pk)];

    // Exact boundary `D_INDEX (1) == V_INBOX (1)`: must refuse and leave record 1 intact.
    assert!(
        b.send(&[], close_ix(rec1), vec![DEPOSIT_CLOSE], &[]).is_err(),
        "DEPOSIT_CLOSE must refuse an unconsumed deposit at D_INDEX == V_INBOX"
    );
    assert!(b.get(&rec1).lamports > 0 && b.get(&rec1).owner == PROGRAM);

    // Consumed deposit `D_INDEX (0) < V_INBOX (1)`: succeeds and closes record 0.
    b.send(&[], close_ix(rec0), vec![DEPOSIT_CLOSE], &[]).unwrap();
    assert_eq!(b.get(&rec0).lamports, 0);

    // Part 2: spoofed non-program-owned vault on read-only `DEPOSIT_CLOSE`.
    // Copy valid vault bytes with `V_INBOX == 1` into a `SYSTEM`-owned account, alongside a real
    // `PROGRAM`-owned deposit record PDA for that spoofed vault address.
    let fake_vault = who(77);
    let mut fake_data = b.get(&b.vault).data;
    fake_data[V_INBOX..V_INBOX + 8].copy_from_slice(&1u64.to_le_bytes());
    let fake_rec = at(&[DEPOSIT_SEED, fake_vault.as_ref(), &0u64.to_le_bytes()]);
    let rec_template = b.get(&rec1);
    let mut rec0_data = rec_template.data.clone();
    rec0_data[D_INDEX..D_INDEX + 8].copy_from_slice(&0u64.to_le_bytes());
    rec0_data[D_PAYER..D_PAYER + 32].copy_from_slice(b.payer.pubkey().as_ref());

    b.put(fake_vault, SYSTEM, 50_000_000, fake_data.clone());
    b.put(fake_rec, PROGRAM, rec_template.lamports, rec0_data);
    let close_fake = vec![ro(fake_vault), rw(fake_rec), rw(b.payer.pubkey())];
    assert!(
        b.send(&[], close_fake.clone(), vec![DEPOSIT_CLOSE], &[]).is_err(),
        "DEPOSIT_CLOSE must refuse a SYSTEM-owned vault account"
    );
    assert!(b.get(&fake_rec).lamports > 0);

    // Positive control: changing only `fake_vault`'s owner to `PROGRAM` allows closing `fake_rec`.
    b.put(fake_vault, PROGRAM, 50_000_000, fake_data);
    b.send(&[], close_fake, vec![DEPOSIT_CLOSE], &[]).unwrap();
    assert_eq!(b.get(&fake_rec).lamports, 0);
}

/// `certified` and `signatures` on `HANDOFF` must refuse both a forged committee member list whose
/// `members_root` differs from the vault's roster and a spoofed non-sysvar account impersonating
/// `Sysvar1nstructions`, while accepting a genuine committee handoff.
#[test]
fn handoff_refuses_forged_members_list_and_spoofed_instructions_sysvar() {
    let mut b = opened(&Terms::new());
    let v = b.get(&b.vault).data;
    let was = Handoff::from_body(*b.vault.as_array(), v[V_COMMITTEE..V_STATE].try_into().unwrap());
    let next = Handoff {
        epoch: was.epoch + 1,
        prev_entry: was.digest(&H),
        prev_closing_batch: v[V_LAST_BATCH..V_SEQ].try_into().unwrap(),
        members_root: [5; 32],
        committee_size: 7,
        fault_bound: 2,
        quorum: 5,
        ..was
    };

    // 1. Forged committee list of the exact expected length (4 keys = 128 bytes) with real Ed25519
    //    signatures from three attacker-controlled keys: `members_root` must refuse.
    let attackers = [91u8, 92, 93, 94].map(|s| Keypair::new_from_array([s; 32]));
    let atk_ix = sealed::signed(&[&attackers[0], &attackers[1], &attackers[2]], &next.to_bytes());
    let atk_data = [&[HANDOFF][..], &next.body(), &[1], &sealed::keys(&attackers)].concat();
    assert!(
        b.send(&[atk_ix], vec![rw(b.vault), ro(sealed::INSTRUCTIONS)], atk_data, &[]).is_err(),
        "HANDOFF must refuse a forged member list whose members_root mismatches the vault"
    );
    assert_eq!(of_vault(&b, V_COMMITTEE), 0);

    // 2. Spoofed instructions sysvar: pass a SYSTEM-owned account whose bytes mimic an Ed25519
    //    precompile instruction at index 0 naming three real committee members with all-zero dummy
    //    signatures, with no real Ed25519 precompile instruction in the transaction.
    let real_members = members();
    let real_pks: Vec<Address> = real_members[..3].iter().map(Signer::pubkey).collect();
    let forged_ed = forged_ed25519_payload(&real_pks, &next.to_bytes());
    let fake_sysvar_addr = who(88);
    b.put(fake_sysvar_addr, SYSTEM, 1_000_000, fake_instructions_sysvar(&sealed::ED25519, &forged_ed));
    // Index 0 in the spoofed sysvar buffer (no real Ed25519 precompile in `before`).
    let spoof_data = [&[HANDOFF][..], &next.body(), &[0], &sealed::keys(&real_members)].concat();
    assert!(
        b.send(&[], vec![rw(b.vault), ro(fake_sysvar_addr)], spoof_data, &[]).is_err(),
        "HANDOFF must refuse a non-sysvar account impersonating Sysvar1nstructions"
    );
    assert_eq!(of_vault(&b, V_COMMITTEE), 0);

    // 3. Positive control: the exact same `next` handoff signed by three real committee members
    //    via real `Sysvar1nstructions` succeeds.
    let good_ix = sealed::signed(&[&real_members[0], &real_members[1], &real_members[2]], &next.to_bytes());
    let good_data = [&[HANDOFF][..], &next.body(), &[1], &sealed::keys(&real_members)].concat();
    b.send(&[good_ix], vec![rw(b.vault), ro(sealed::INSTRUCTIONS)], good_data, &[]).unwrap();
    assert_eq!(of_vault(&b, V_COMMITTEE), 1);
}

/// `CHECK_FLOWS` must refuse a check account whose phase is not `DONE` (covering every non-`DONE`
/// machine phase `UPLOAD..FINAL`, `SETTLED`, and `u64::MAX`), while accepting once `PHASE == DONE`.
#[test]
fn check_flows_refuses_unfinished_check_account() {
    use super::settle::*;
    use dsig_solana_wire::semvm::machine::{
        FACTORS, FINAL, LEAVES, PROGRAM as CHECK_PROGRAM, SETTLED, TREE, UPLOAD, c,
    };
    use dsig_solana_wire::semvm::settle::DEPOSIT as IN;

    let mut b = vault(Kind::Committee, &CIRCUIT);
    b.clock(200, 1_000);
    let of = paid_in(&mut b);
    said(&mut b, &of);
    finished(&mut b);

    let orig_acct = b.get(&CHECK);
    let phase_off = c::PHASE * 8;
    for bad_phase in [UPLOAD, CHECK_PROGRAM, FACTORS, LEAVES, TREE, FINAL, SETTLED, u64::MAX] {
        let mut acct = orig_acct.clone();
        acct.data[phase_off..phase_off + 8].copy_from_slice(&bad_phase.to_le_bytes());
        b.put(CHECK, orig_acct.owner, orig_acct.lamports, acct.data);
        assert!(
            b.send(&[], on_check(&b), flat(IN, &of.deposits[..1]), &[]).is_err(),
            "CHECK_FLOWS must refuse a check account whose PHASE == {bad_phase} (!= DONE)"
        );
    }

    // Positive control: restoring only the saved `DONE` check account allows CHECK_FLOWS.
    b.put(CHECK, orig_acct.owner, orig_acct.lamports, orig_acct.data);
    b.send(&[], on_check(&b), flat(IN, &of.deposits[..1]), &[]).unwrap();
}
