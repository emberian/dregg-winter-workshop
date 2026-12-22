// SPDX-License-Identifier: AGPL-3.0-or-later
//! The one transaction that judges a single-hop receipt (`SINGLE_HOP_COLUMN_SLASH`,
//! [`dreggference_wire::hop_slash`]). The evidence payload
//! ([`dreggference_wire::hop_slash::host::build_payload`]) is staged with the builders of
//! [`crate::scan_slash`], and the operator's signature is proved in a job opened by
//! [`crate::pq_receipt::ix_open_mldsa_layer_job_in`].

use dreggference_wire::hop_slash::{ix, HopReceipt};
use dreggference_wire::receipt::{sha256, DeploymentDomain, TabPayerProof};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::bond_dispute::opslash_pda;
use crate::pq_receipt::mldsa_job_pda;
use crate::{config_pda, model_pda, operator_bond_pda, operator_vault_pda, token_2022_program_address};

/// `challenger` owns `evidence` and the `ACCEPTED` job. `finder` opens the receipt's `tab` to its payer, who
/// owns `finder_dregg` and is paid the finder share; with `None` the treasury takes the whole
/// slash. The transaction must request a compute budget that covers the `K`-term product.
#[allow(clippy::too_many_arguments)]
pub fn ix_single_hop_column_slash(
    program: &Address,
    cluster_genesis: &[u8; 32],
    challenger: &Address,
    evidence: &Address,
    receipt: &HopReceipt,
    finder: Option<&TabPayerProof>,
    finder_dregg: &Address,
    treasury_dregg: &Address,
    dregg_mint: &Address,
) -> Instruction {
    let worker = Address::new_from_array(receipt.worker);
    let deployment = DeploymentDomain::new(program.to_bytes(), *cluster_genesis);
    let digest = receipt.digest_in(sha256, &deployment);
    let mut data = vec![ix::SINGLE_HOP_COLUMN_SLASH];
    if let Some(finder) = finder {
        data.extend_from_slice(&finder.encode());
    }
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*challenger, true),
            AccountMeta::new_readonly(config_pda(program).0, false),
            AccountMeta::new(operator_bond_pda(program, &worker).0, false),
            AccountMeta::new(operator_vault_pda(program, &worker).0, false),
            AccountMeta::new(*finder_dregg, false),
            AccountMeta::new(*treasury_dregg, false),
            AccountMeta::new_readonly(*dregg_mint, false),
            AccountMeta::new_readonly(token_2022_program_address(), false),
            AccountMeta::new_readonly(model_pda(program, receipt.model_id).0, false),
            AccountMeta::new(*evidence, false),
            AccountMeta::new(mldsa_job_pda(program, &digest, challenger), false),
            AccountMeta::new(opslash_pda(program, &worker, &digest), false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data,
    }
}
