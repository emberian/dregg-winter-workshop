// SPDX-License-Identifier: Apache-2.0 OR MIT
//! PDA derivation and instruction builders for bond-direct `Dispute58` slashing
//! (`OPEN_BOND_DISPUTE`, `SETTLE_BOND_SLASH`, `RELEASE_BOND_DISPUTE`).

use dreggference_wire::receipt::{
    ed25519_ix_data, ix, qauth_message, qauth_message_in, sha256, stream_attest_message,
    stream_attest_message_in, DeploymentDomain, OpenBondDisputeArgs, StreamReceipt, TabPayerProof,
    SEED_BONDCASE, SEED_OPSLASH,
};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::pq_receipt::mldsa_job_pda;
use crate::ed448_slash::node_id_pda;
use crate::{
    config_pda, dispute58_program_pda, ed25519_program_address, instructions_sysvar_address,
    model_pda, operator_bond_pda, operator_vault_pda, token_2022_program_address,
};

/// An `Ed25519SigVerify` precompile instruction over `(pubkey, signature, message)` entries.
pub fn ix_ed25519(entries: &[(&[u8; 32], &[u8; 64], &[u8])]) -> Instruction {
    Instruction {
        program_id: ed25519_program_address(),
        accounts: vec![],
        data: ed25519_ix_data(entries),
    }
}

pub fn bond_dispute_record_pda(program: &Address, dispute58_case: &Address) -> Address {
    Address::find_program_address(&[SEED_BONDCASE, dispute58_case.as_ref()], program).0
}

pub fn opslash_pda(program: &Address, worker: &Address, receipt_digest: &[u8; 32]) -> Address {
    Address::find_program_address(&[SEED_OPSLASH, worker.as_ref(), receipt_digest], program).0
}

/// `Ed25519SigVerify` precompile instruction covering BOTH the worker's `StreamReceipt` signature
/// and the client's `QAUTH` signature (`query_root`, `ksk_root`, `min_slot`). Must immediately
/// precede `OPEN_BOND_DISPUTE`.
pub fn ix_stream_receipt_sig(
    receipt: &StreamReceipt,
    worker_sig: &[u8; 64],
    client_pubkey: &[u8; 32],
    min_slot: u64,
    client_qauth_sig: &[u8; 64],
) -> Instruction {
    let attest_msg = stream_attest_message(&receipt.digest(sha256));
    let qauth_msg = qauth_message(
        &receipt.tab,
        receipt.seq,
        &receipt.query_root,
        &receipt.ksk_root,
        min_slot,
        receipt.fee,
    );
    ix_ed25519(&[
        (&receipt.worker, worker_sig, &attest_msg),
        (client_pubkey, client_qauth_sig, &qauth_msg),
    ])
}

/// Deployment-bound (`v2`) `Ed25519SigVerify` precompile covering both worker `SATTS/v2` and
/// client `QAUTH/v2` signatures.
pub fn ix_stream_receipt_sig_in(
    deployment: &DeploymentDomain,
    receipt: &StreamReceipt,
    worker_sig: &[u8; 64],
    client_pubkey: &[u8; 32],
    min_slot: u64,
    client_qauth_sig: &[u8; 64],
) -> Instruction {
    let attest_msg = stream_attest_message_in(deployment, &receipt.digest_in(sha256, deployment));
    let qauth_msg = qauth_message_in(
        deployment,
        &receipt.tab,
        receipt.seq,
        &receipt.query_root,
        &receipt.ksk_root,
        min_slot,
        receipt.fee,
    );
    ix_ed25519(&[
        (&receipt.worker, worker_sig, &attest_msg),
        (client_pubkey, client_qauth_sig, &qauth_msg),
    ])
}

/// Precompile carrying only the client's `QAUTH` for a `DRGCHN/SRCPT/v2` dispute. The worker's
/// `ML-DSA-44` signature is proved by the accepted job; no worker `Ed25519` entry exists.
pub fn ix_worker_receipt_client_sig(
    args: &OpenBondDisputeArgs,
    client_qauth_sig: &[u8; 64],
) -> Instruction {
    assert!(args.worker_binding.is_some(), "v2 worker receipt binding required");
    let qauth_msg = args.qauth_message();
    ix_ed25519(&[(&args.client_pubkey, client_qauth_sig, &qauth_msg)])
}

/// Deployment-bound (`DRGCHN/SRCPT/v4` + `DRGCHN/QAUTH/v2`) client `QAUTH` precompile.
pub fn ix_worker_receipt_client_sig_in(
    deployment: &DeploymentDomain,
    args: &OpenBondDisputeArgs,
    client_qauth_sig: &[u8; 64],
) -> Instruction {
    assert!(args.worker_binding.is_some(), "v4 worker receipt binding required");
    let qauth_msg = args.qauth_message_in(deployment);
    ix_ed25519(&[(&args.client_pubkey, client_qauth_sig, &qauth_msg)])
}

/// `OPEN_BOND_DISPUTE`; `challenger`'s `ML-DSA-44` job for this receipt
/// ([`crate::pq_receipt`]) must be `ACCEPTED`.
pub fn ix_open_bond_dispute(
    program: &Address,
    court: &Address,
    challenger: &Address,
    args: &OpenBondDisputeArgs,
) -> Instruction {
    let worker = Address::new_from_array(args.receipt.worker);
    let receipt_digest = args.receipt_digest(sha256);
    ix_open_bond_dispute_with_data(
        program,
        court,
        challenger,
        &worker,
        args.receipt.model_id,
        &receipt_digest,
        args.worker_binding.is_some(),
        args.encode(),
    )
}

/// Deployment-bound `OPEN_BOND_DISPUTE` (`cluster_genesis != [0u8; 32]`).
pub fn ix_open_bond_dispute_in(
    program: &Address,
    cluster_genesis: &[u8; 32],
    court: &Address,
    challenger: &Address,
    args: &OpenBondDisputeArgs,
) -> Option<Instruction> {
    let data = args.encode_in(cluster_genesis)?;
    let domain = DeploymentDomain::new(*program.as_array(), *cluster_genesis);
    let worker = Address::new_from_array(args.receipt.worker);
    let receipt_digest = args.receipt_digest_in(sha256, &domain);
    Some(ix_open_bond_dispute_with_data(
        program,
        court,
        challenger,
        &worker,
        args.receipt.model_id,
        &receipt_digest,
        args.worker_binding.is_some(),
        data,
    ))
}

#[allow(clippy::too_many_arguments)]
fn ix_open_bond_dispute_with_data(
    program: &Address,
    court: &Address,
    challenger: &Address,
    worker: &Address,
    model_id: u64,
    receipt_digest: &[u8; 32],
    has_worker_binding: bool,
    data: Vec<u8>,
) -> Instruction {
    let (d58_pda, _) = dispute58_program_pda(court, program, worker, receipt_digest, challenger);
    let bondcase = bond_dispute_record_pda(program, &d58_pda);
    let mut accounts = vec![
        AccountMeta::new(*challenger, true),
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new(operator_bond_pda(program, worker).0, false),
        AccountMeta::new_readonly(model_pda(program, model_id).0, false),
        AccountMeta::new(bondcase, false),
        AccountMeta::new(d58_pda, false),
        AccountMeta::new_readonly(system_program::ID, false),
        AccountMeta::new_readonly(*court, false),
        AccountMeta::new_readonly(instructions_sysvar_address(), false),
        AccountMeta::new(mldsa_job_pda(program, receipt_digest, challenger), false),
    ];
    if has_worker_binding {
        accounts.push(AccountMeta::new_readonly(node_id_pda(program, worker).0, false));
    }
    Instruction {
        program_id: *program,
        accounts,
        data,
    }
}

/// `SETTLE_BOND_SLASH` of a convicted case `challenger` opened. `finder` opens the disputed
/// receipt's `tab` to its payer, who owns `finder_dregg` and is paid the finder share; with
/// `None` the treasury takes the whole slash and `finder_dregg` is not read.
#[allow(clippy::too_many_arguments)]
pub fn ix_settle_bond_slash(
    program: &Address,
    payer: &Address,
    challenger: &Address,
    worker: &Address,
    dispute58_case: &Address,
    receipt_digest: &[u8; 32],
    finder: Option<&TabPayerProof>,
    finder_dregg: &Address,
    treasury_dregg: &Address,
    dregg_mint: &Address,
) -> Instruction {
    let mut data = vec![ix::SETTLE_BOND_SLASH];
    if let Some(finder) = finder {
        data.extend_from_slice(&finder.encode());
    }
    Instruction {
        program_id: *program,
        data,
        accounts: vec![
            AccountMeta::new(*payer, true),
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(bond_dispute_record_pda(program, dispute58_case), false),
            AccountMeta::new(operator_bond_pda(program, worker).0, false),
            AccountMeta::new(operator_vault_pda(program, worker).0, false),
            AccountMeta::new(*finder_dregg, false),
            AccountMeta::new(*treasury_dregg, false),
            AccountMeta::new_readonly(*dregg_mint, false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
            AccountMeta::new_readonly(*dispute58_case, false),
            AccountMeta::new(opslash_pda(program, worker, receipt_digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
            AccountMeta::new(*challenger, false),
        ],
    }
}

pub fn ix_release_bond_dispute(
    program: &Address,
    challenger: &Address,
    worker: &Address,
    dispute58_case: &Address,
    receipt_digest: &[u8; 32],
) -> Instruction {
    Instruction {
        program_id: *program,
        data: vec![ix::RELEASE_BOND_DISPUTE],
        accounts: vec![
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(bond_dispute_record_pda(program, dispute58_case), false),
            AccountMeta::new_readonly(*dispute58_case, false),
            AccountMeta::new(operator_bond_pda(program, worker).0, false),
            AccountMeta::new(*challenger, false),
            AccountMeta::new_readonly(opslash_pda(program, worker, receipt_digest), false),
        ],
    }
}

/// Opening of a weight block. A single-matrix model uses `None` for
/// `manifest`. A layered model supplies its entry and leaf-to-root siblings.
pub struct ScaleOpening<'a> {
    pub manifest: Option<(&'a dreggference_wire::receipt::ManifestEntry, &'a [u8])>,
    pub col_j: u32,
    pub g: u32,
    pub block: &'a [u8; dreggference_wire::col_dispute::PTQ1_BLOCK_BYTES],
    pub wcol_path: &'a [u8],
    pub wmat_path: &'a [u8],
}

/// Permissionless admissibility challenge. Check both paths and scale against
/// the fetched model before encoding. The program rechecks its current record.
pub fn ix_dispute_undecodable_scale(
    program: &Address,
    model: &dreggference_wire::protocol::ModelRecord,
    opening: &ScaleOpening<'_>,
) -> Option<Instruction> {
    use dreggference_wire::col_dispute::{
        dispute58::{verify_undecodable_block_scale, ScaleMode},
        COL_DISPUTE_MAX_N, TILE,
    };
    use dreggference_wire::receipt::{dispute58_width, manifest_root_from_path_bytes};

    if model.block_admissible_flag != 1 || model.w_mat_root == [0; 32] {
        return None;
    }
    let (idx, root, k, n) = match (model.num_layers, opening.manifest) {
        (1, None) => (0, model.w_mat_root, model.dim_k, model.dim_n),
        (layers, Some((entry, path))) => {
            if manifest_root_from_path_bytes(sha256, layers, entry, path)? != model.w_mat_root {
                return None;
            }
            (entry.matrix_idx, entry.matrix_ptq1_root, entry.dim_k, entry.dim_n)
        }
        _ => return None,
    };
    if !dispute58_width(k) || n == 0 || n % TILE as u32 != 0 || n as usize > COL_DISPUTE_MAX_N {
        return None;
    }
    verify_undecodable_block_scale(
        sha256,
        &root,
        k as usize,
        n as usize,
        ScaleMode::from_u8(model.scale_mode)?,
        model.scale_shift_s,
        opening.col_j,
        opening.g,
        opening.block,
        opening.wcol_path,
        opening.wmat_path,
    )
    .ok()?;

    let mut data = vec![dreggference_wire::protocol::ix::DISPUTE_UNDECODABLE_SCALE];
    for v in [idx, opening.col_j, opening.g] {
        data.extend_from_slice(&v.to_le_bytes());
    }
    data.extend_from_slice(opening.block);
    if let Some((entry, path)) = opening.manifest {
        data.extend_from_slice(&entry.encode());
        data.extend_from_slice(path);
    }
    data.extend_from_slice(opening.wcol_path);
    data.extend_from_slice(opening.wmat_path);
    Some(Instruction {
        program_id: *program,
        accounts: vec![AccountMeta::new(model_pda(program, model.model_id).0, false)],
        data,
    })
}

#[test]
fn scale_opening_authenticates_single_and_manifest_layouts() {
    use dreggference_wire::col_dispute::{
        dispute58::{hash_wcol_leaf, hash_wmat_leaf, tree_depth, ScaleMode, DOM_WCOL_NODE, DOM_WMAT_NODE},
        PTQ1_BLOCK_BYTES, TILE,
    };
    use dreggference_wire::protocol::{ix::DISPUTE_UNDECODABLE_SCALE, ModelRecord};
    use dreggference_wire::receipt::{manifest_root_from_path_bytes, ManifestEntry};

    let program = Address::new_unique();
    let mut block = [0; PTQ1_BLOCK_BYTES];
    block[26..28].copy_from_slice(&0x7c00u16.to_le_bytes()); // f16 infinity
    let col = vec![0; tree_depth(5120 / TILE) * 32];
    let mat = vec![0; tree_depth(128) * 32];
    let mut root = hash_wcol_leaf(sha256, 0, &block);
    for sibling in col.chunks_exact(32) {
        root = sha256(&[DOM_WCOL_NODE, &root, sibling]);
    }
    root = hash_wmat_leaf(sha256, 0, &root);
    for sibling in mat.chunks_exact(32) {
        root = sha256(&[DOM_WMAT_NODE, &root, sibling]);
    }
    let mut model = ModelRecord {
        model_id: 77,
        registrar: [1; 32],
        ptq1_merkle_root: root,
        dim_m: 1,
        dim_k: 5120,
        dim_n: 128,
        dim_r: 128,
        num_layers: 1,
        block_admissible_flag: 1,
        creator_royalty_pubkey: [0; 32],
        royalty_bps: 0,
        bump: model_pda(&program, 77).1,
        w_mat_root: root,
        h_mat_root: [0; 32],
        case_a_len: 0,
        scale_mode: ScaleMode::F16Scaled as u8,
        scale_shift_s: 0,
    };
    let entry = ManifestEntry { matrix_idx: 1, dim_k: 5120, dim_n: 128, matrix_ptq1_root: root };
    let path = [3; 32];
    let mut opening = ScaleOpening {
        manifest: None, col_j: 0, g: 0, block: &block, wcol_path: &col, wmat_path: &mat,
    };
    let build = |m: &ModelRecord, o: &ScaleOpening<'_>| ix_dispute_undecodable_scale(&program, m, o);
    let single = build(&model, &opening).unwrap();
    assert_eq!(single.accounts, vec![AccountMeta::new(model_pda(&program, 77).0, false)]);
    assert_eq!(single.data[0], DISPUTE_UNDECODABLE_SCALE);
    assert_eq!(&single.data[1..13], &[0; 12]);
    assert_eq!(&single.data[13..], [&block[..], &col, &mat].concat());
    model.scale_mode = ScaleMode::ColMaxNorm7Int as u8; // Every signed i16 is decodable.
    assert!(build(&model, &opening).is_none());
    model.scale_mode = ScaleMode::F16Scaled as u8;
    model.num_layers = 2;
    model.w_mat_root = manifest_root_from_path_bytes(sha256, 2, &entry, &path).unwrap();
    assert!(build(&model, &opening).is_none());
    opening.manifest = Some((&entry, &path));
    let layered = build(&model, &opening).unwrap();
    assert_eq!(layered.accounts, single.accounts);
    assert_eq!(&layered.data[1..5], &1u32.to_le_bytes());
    assert_eq!(&layered.data[5..13], &[0; 8]);
    assert_eq!(&layered.data[13..], [&block[..], &entry.encode(), &path, &col, &mat].concat());
    opening.manifest = Some((&entry, &[0; 32]));
    assert!(build(&model, &opening).is_none());
    opening.manifest = Some((&entry, &path));
    opening.wmat_path = &mat[1..];
    assert!(build(&model, &opening).is_none());
}
