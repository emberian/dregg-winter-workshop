// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction builders for the non-interactive column-scan slash: creating and filling the
//! challenger's evidence account, and the one transaction that judges it
//! (`INSTANT_SCAN_COLUMN_SLASH`, preceded by [`crate::bond_dispute::ix_stream_receipt_sig`]).

use dreggference_wire::receipt::{sha256, OpenBondDisputeArgs, TabPayerProof};
use dreggference_wire::scan_slash::host::build_payload;
use dreggference_wire::scan_slash::{ix, ScanEvidenceHeader, MAX_WRITE_CHUNK};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::bond_dispute::opslash_pda;
use crate::ed448_slash::node_id_pda;
use crate::pq_receipt::mldsa_job_pda;
use crate::{
    config_pda, instructions_sysvar_address, model_pda, operator_bond_pda, operator_vault_pda,
    token_2022_program_address,
};

/// The evidence payload for `dispute` (built without a `b*` opening) and a scan opening
/// ([`dreggference_wire::scan_slash::host::build_opening`]). `None` if the dispute carries a
/// `b*` opening or is too long to frame.
pub fn scan_evidence_payload(dispute: &OpenBondDisputeArgs, opening: &[u8]) -> Option<Vec<u8>> {
    if dispute.b_star_opening.is_some() {
        return None;
    }
    build_payload(&dispute.encode()[1..], opening)
}

/// Byte length of the evidence account holding `payload`.
pub fn scan_evidence_account_len(payload: &[u8]) -> usize {
    ScanEvidenceHeader::LEN + payload.len()
}

/// The system-program `CreateAccount` that allocates the evidence account `evidence` (a fresh
/// keypair that signs the transaction) of `space` bytes, owned by `program`, funded by
/// `challenger` with `lamports` (the rent-exempt minimum for `space`). Send it in the same
/// transaction as [`ix_init_scan_evidence`].
pub fn ix_create_scan_evidence_account(
    program: &Address,
    challenger: &Address,
    evidence: &Address,
    lamports: u64,
    space: usize,
) -> Instruction {
    let mut data = Vec::with_capacity(4 + 8 + 8 + 32);
    data.extend_from_slice(&0u32.to_le_bytes()); // SystemInstruction::CreateAccount
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&(space as u64).to_le_bytes());
    data.extend_from_slice(program.as_ref());
    Instruction {
        program_id: system_program::ID,
        accounts: vec![AccountMeta::new(*challenger, true), AccountMeta::new(*evidence, true)],
        data,
    }
}

/// `INIT_SCAN_EVIDENCE`: record `challenger` as the owner of the blank `evidence` account.
pub fn ix_init_scan_evidence(program: &Address, challenger: &Address, evidence: &Address) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new_readonly(*challenger, true),
            AccountMeta::new(*evidence, false),
        ],
        data: vec![ix::INIT_SCAN_EVIDENCE],
    }
}

/// The `WRITE_SCAN_EVIDENCE` instructions that copy `payload` into `evidence`, one per
/// transaction, in any order.
pub fn ix_write_scan_evidence(
    program: &Address,
    challenger: &Address,
    evidence: &Address,
    payload: &[u8],
) -> Vec<Instruction> {
    writes_at(program, challenger, evidence, 0, payload).collect()
}

/// Split one packet's payload subject to the on-chain per-write bound.
pub(crate) fn writes_at<'a>(
    program: &'a Address,
    challenger: &'a Address,
    evidence: &'a Address,
    offset: usize,
    payload: &'a [u8],
) -> impl Iterator<Item = Instruction> + 'a {
    payload.chunks(MAX_WRITE_CHUNK).enumerate().map(move |(i, chunk)| {
        let mut data = Vec::with_capacity(5 + chunk.len());
        data.push(ix::WRITE_SCAN_EVIDENCE);
        data.extend_from_slice(&((offset + i * MAX_WRITE_CHUNK) as u32).to_le_bytes());
        data.extend_from_slice(chunk);
        Instruction {
            program_id: *program,
            accounts: vec![
                AccountMeta::new_readonly(*challenger, true),
                AccountMeta::new(*evidence, false),
            ],
            data,
        }
    })
}

/// `CLOSE_SCAN_EVIDENCE`: withdraw an evidence account and its rent.
pub fn ix_close_scan_evidence(program: &Address, challenger: &Address, evidence: &Address) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![AccountMeta::new(*challenger, true), AccountMeta::new(*evidence, false)],
        data: vec![ix::CLOSE_SCAN_EVIDENCE],
    }
}

/// `INSTANT_SCAN_COLUMN_SLASH` for the receipt of `dispute`, judged from `evidence`.
/// `challenger` owns the evidence and holds the `ACCEPTED` `ML-DSA-44` job for the receipt
/// ([`crate::pq_receipt`]). `finder` opens the receipt's `tab` to its payer, who owns
/// `finder_dregg` and is paid the finder share; with `None` the treasury takes the whole slash
/// and `finder_dregg` is not read. The instruction
/// before it must be [`crate::bond_dispute::ix_stream_receipt_sig`] for the same receipt, and
/// the transaction must request a compute budget that covers a scan of the whole column
/// ([`dreggference_wire::scan_slash`]).
#[allow(clippy::too_many_arguments)]
pub fn ix_instant_scan_column_slash(
    program: &Address,
    challenger: &Address,
    evidence: &Address,
    dispute: &OpenBondDisputeArgs,
    finder: Option<&TabPayerProof>,
    finder_dregg: &Address,
    treasury_dregg: &Address,
    dregg_mint: &Address,
) -> Instruction {
    let worker = Address::new_from_array(dispute.receipt.worker);
    let receipt_digest = dispute.receipt_digest(sha256);
    let mut accounts = vec![
        AccountMeta::new(*challenger, true),
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new(operator_bond_pda(program, &worker).0, false),
        AccountMeta::new(operator_vault_pda(program, &worker).0, false),
        AccountMeta::new(*finder_dregg, false),
        AccountMeta::new(*treasury_dregg, false),
        AccountMeta::new_readonly(*dregg_mint, false),
        AccountMeta::new_readonly(token_2022_program_address(), false),
        AccountMeta::new_readonly(model_pda(program, dispute.receipt.model_id).0, false),
        AccountMeta::new(*evidence, false),
        AccountMeta::new(mldsa_job_pda(program, &receipt_digest, challenger), false),
        AccountMeta::new(opslash_pda(program, &worker, &receipt_digest), false),
        AccountMeta::new_readonly(system_program::ID, false),
        AccountMeta::new_readonly(instructions_sysvar_address(), false),
    ];
    if dispute.worker_binding.is_some() {
        accounts.push(AccountMeta::new_readonly(node_id_pda(program, &worker).0, false));
    }
    let mut data = vec![ix::INSTANT_SCAN_COLUMN_SLASH];
    if let Some(finder) = finder {
        data.extend_from_slice(&finder.encode());
    }
    Instruction {
        program_id: *program,
        data,
        accounts,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::receipt::{OpenBondDisputeArgsRef, StreamReceipt, WorkerReceiptBinding};
    use dreggference_wire::scan_slash::{accounts as acc, decode_write, split_payload};

    #[test]
    fn evidence_staging_and_slash_match_the_program_layouts() {
        let a = |b: u8| Address::new_from_array([b; 32]);
        let (program, challenger, evidence) = (a(1), a(2), a(3));
        let mut dispute = OpenBondDisputeArgs {
            receipt: StreamReceipt {
                tab: [0xC1; 32],
                worker: [0x11; 32],
                model_id: 7,
                matrix_idx: 0,
                m_rows: 4,
                seq: 11,
                issued_slot: 500,
                query_root: [0x21; 32],
                ksk_root: [0x31; 32],
                y_root: [0x41; 32],
                b_star_root: [0x51; 32],
                fee: 1_000,
            },
            client_pubkey: [0x61; 32],
            min_slot: 490,
            worker_binding: None,
            manifest: None,
            h_manifest: None,
            b_star_opening: None,
        };
        let opening = vec![0x5A; 2_345];
        let payload = scan_evidence_payload(&dispute, &opening).unwrap();
        let (body, back) = split_payload(&payload).unwrap();
        assert_eq!(back, &opening[..]);
        let decoded = OpenBondDisputeArgsRef::decode(body).unwrap();
        assert_eq!(decoded.into_receipt(dispute.receipt.worker, 7), dispute.receipt);

        // The writes cover the payload exactly, each inside the program's chunk bound.
        let writes = ix_write_scan_evidence(&program, &challenger, &evidence, &payload);
        let mut staged = vec![0u8; payload.len()];
        for w in &writes {
            assert_eq!((w.data[0], w.accounts.len()), (ix::WRITE_SCAN_EVIDENCE, acc::STAGE_LEN));
            let (offset, bytes) = decode_write(&w.data[1..], payload.len()).unwrap();
            staged[offset..offset + bytes.len()].copy_from_slice(bytes);
        }
        assert_eq!(staged, payload);
        assert_eq!(writes.len(), payload.len().div_ceil(MAX_WRITE_CHUNK));

        let space = scan_evidence_account_len(&payload);
        let create = ix_create_scan_evidence_account(&program, &challenger, &evidence, 99, space);
        assert_eq!(create.program_id, system_program::ID);
        assert_eq!(create.data.len(), 52);
        assert_eq!(&create.data[20..], program.as_ref());
        assert_eq!(ix_init_scan_evidence(&program, &challenger, &evidence).accounts.len(), acc::STAGE_LEN);
        assert_eq!(ix_close_scan_evidence(&program, &challenger, &evidence).accounts.len(), acc::CLOSE_LEN);

        let slash =
            ix_instant_scan_column_slash(&program, &challenger, &evidence, &dispute, None, &a(8), &a(9), &a(10));
        assert_eq!(slash.data, vec![ix::INSTANT_SCAN_COLUMN_SLASH]);
        let payer = TabPayerProof::PqTab { payer: [0x62; 32], nonce: [0x63; 32], bump: 254 };
        let paid = ix_instant_scan_column_slash(
            &program, &challenger, &evidence, &dispute, Some(&payer), &a(8), &a(9), &a(10),
        );
        assert_eq!(TabPayerProof::decode(&paid.data[1..]), Some(payer));
        assert_eq!(paid.accounts[acc::SLASH_FINDER_DREGG].pubkey, a(8));
        assert_eq!(slash.accounts.len(), acc::SLASH_LEN);
        assert_eq!(slash.accounts[acc::SLASH_EVIDENCE].pubkey, evidence);
        assert_eq!(slash.accounts[acc::SLASH_SYSTEM].pubkey, system_program::ID);
        assert_eq!(slash.accounts[acc::SLASH_INSTRUCTIONS].pubkey, instructions_sysvar_address());
        assert_eq!(
            slash.accounts[acc::SLASH_OPSLASH].pubkey,
            opslash_pda(&program, &a(0x11), &dispute.receipt_digest(sha256))
        );

        dispute.worker_binding = Some(WorkerReceiptBinding {
            ed448_pk: [0x71; 57],
            mldsa44_pk_hash: [0x81; 32],
        });
        let worker_payload = scan_evidence_payload(&dispute, &opening).unwrap();
        let (worker_body, _) = split_payload(&worker_payload).unwrap();
        assert!(OpenBondDisputeArgsRef::decode(worker_body).unwrap().worker_binding.is_some());
        let worker_slash =
            ix_instant_scan_column_slash(&program, &challenger, &evidence, &dispute, None, &a(8), &a(9), &a(10));
        assert_eq!(worker_slash.accounts.len(), acc::SLASH_LEN_WITH_NODE_ID);
        assert_eq!(
            worker_slash.accounts[acc::SLASH_NODE_ID].pubkey,
            node_id_pda(&program, &a(0x11)).0
        );
        assert_eq!(
            worker_slash.accounts[acc::SLASH_OPSLASH].pubkey,
            opslash_pda(&program, &a(0x11), &dispute.receipt_digest(sha256))
        );

        // A dispute that carries a `b*` opening is the court's, not evidence for this path.
        dispute.b_star_opening = Some((0, 0, 1, vec![0u8; 32]));
        assert_eq!(scan_evidence_payload(&dispute, &opening), None);
    }
}
