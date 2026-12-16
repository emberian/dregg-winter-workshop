//! Simulated chain records and deterministic public test keys for local
//! exercises only. The directory checks both real signatures at admission.
use super::super::{
    Ed448SigningKey, HostedLayers, ModelRecord, OperatorBond, OperatorChainState,
    OperatorNodeIdentity, ReceiptPqKey, SignedWorkerAdvert, WorkerAdvertPayload,
    WorkerClusterDirectory,
};

pub fn directory() -> WorkerClusterDirectory {
    WorkerClusterDirectory::new([7; 32], [9; 32], 77, [3; 32], 100)
}

pub fn provider(
    seed: u8,
    endpoint: &str,
    slot: u64,
) -> (SignedWorkerAdvert, OperatorChainState, ReceiptPqKey) {
    let ed = Ed448SigningKey::from_seed([seed; 57]);
    let pq = ReceiptPqKey::from_ed448(&ed);
    let operator = [seed; 32];
    let mut state = chain_state(operator, &ed, &pq, 1, 0, 1000);
    state.model.num_layers = 24;
    state.identity.operator_id = [seed; 32];
    let advert = SignedWorkerAdvert::sign(
        WorkerAdvertPayload {
            cluster_genesis: [7; 32],
            program_id: [9; 32],
            operator_pubkey: operator,
            endpoint_url: endpoint.into(),
            model_id: 77,
            manifest_root: [3; 32],
            hosted_layers: HostedLayers::full_range(24),
            col_shard_assignment: None,
            min_unit_price: 80,
            max_packed_rows: 8,
            load_permille: 0,
            announced_slot: slot,
        },
        &ed,
        &pq,
    )
    .expect("valid fixture advert");
    (advert, state, pq)
}

fn chain_state(
    operator: [u8; 32],
    ed: &Ed448SigningKey,
    pq: &ReceiptPqKey,
    active: u8,
    unbonding: u64,
    bond: u64,
) -> OperatorChainState {
    OperatorChainState {
        identity: OperatorNodeIdentity {
            operator,
            operator_id: [1; 32],
            ed448_pk: ed.verifying_key().0,
            x448_pk: [2; 56],
            pq_root: [3; 32],
            verified: 1,
            bump: 0,
            mldsa44_pk_hash: pq.pk_hash(),
            prev_operator_id: [0; 32],
            prev_ed448_pk: [0; 57],
            prev_pq_root: [0; 32],
            prev_mldsa44_pk_hash: [0; 32],
            rotated_at_slot: 0,
            prev_valid_until_slot: 0,
            generation: 0,
        },
        bond: OperatorBond {
            operator,
            vault: [4; 32],
            bonded_amount: bond,
            unbonding_amount: unbonding,
            unbond_requested_slot: 0,
            unbond_ready_slot: 0,
            withdraw_locked_until_slot: 0,
            epochs_clean: 0,
            reputation_weight: 0,
            slashed_count: 0,
            active_challenges: 0,
            active_disputes: 0,
            total_slashed: 0,
            auto_compound: 0,
            active,
            bump: 0,
            vault_bump: 0,
            last_clean_epoch: 0,
        },
        model: ModelRecord {
            model_id: 77,
            registrar: [5; 32],
            ptq1_merkle_root: [3; 32],
            dim_m: 1,
            dim_k: 128,
            dim_n: 128,
            dim_r: 128,
            num_layers: 2,
            block_admissible_flag: 1,
            creator_royalty_pubkey: [0; 32],
            royalty_bps: 0,
            bump: 0,
            w_mat_root: [6; 32],
            h_mat_root: [7; 32],
            case_a_len: 0,
            scale_mode: 0,
            scale_shift_s: 0,
        },
    }
}
