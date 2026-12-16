// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A local discovery round. Only the client's draw changes with the request seed.
//! The operator keys are public fixtures and sign fixed lab payloads exclusively.

use dreggference_wire::ed448_slash::OperatorNodeIdentity;
use dreggference_wire::protocol::{ModelRecord, OperatorBond};
use dreggference_wire::receipt::{manifest_root, sha256, ManifestEntry};
use serde_json::{json, Value};

use crate::inference::{Ptq1MatrixWorker, PTQ1_GROUP, PTQ1_TILE_BYTES};
use crate::operator_keys::{derive_operator_keys, OperatorKeys};
use crate::worker_discovery::{
    DiscoveryError, HostedLayers, OperatorChainState, SignedWorkerAdvert, SignedWorkerAdvertJson, WorkerAdvertPayload,
    WorkerClusterDirectory,
};

const SLOT: u64 = 500;
const LAYERS: u16 = 2;

pub(super) fn handle_run(body: &Value) -> (u16, Value) {
    let seed = match super::demo_seed(body) {
        Ok(seed) => seed,
        Err(response) => return response,
    };
    match run(seed) {
        Ok(report) => (200, report),
        Err(err) => super::refused(format!("Worker discovery failed ({err:?})")),
    }
}

fn publish_model() -> Result<ModelRecord, DiscoveryError> {
    let side = PTQ1_GROUP as u32;
    let mut entries = Vec::new();
    for matrix_idx in 0..u32::from(LAYERS) {
        let mut tile = vec![0; PTQ1_TILE_BYTES];
        tile[PTQ1_TILE_BYTES - PTQ1_GROUP..].fill(1 + matrix_idx as u8);
        let matrix_ptq1_root = Ptq1MatrixWorker::new_with_k(1, side, side)
            .and_then(|w| w.with_weight_tiles(tile))
            .and_then(|w| w.weight_root())
            .map_err(|_| DiscoveryError::Malformed("lab weight tile"))?;
        entries.push(ManifestEntry {
            matrix_idx,
            dim_k: side,
            dim_n: side,
            matrix_ptq1_root,
        });
    }
    Ok(ModelRecord {
        model_id: 77,
        registrar: [5; 32],
        ptq1_merkle_root: manifest_root(sha256, &entries).ok_or(DiscoveryError::ModelMismatch)?,
        dim_m: 1,
        dim_k: side,
        dim_n: side,
        dim_r: side,
        num_layers: u32::from(LAYERS),
        block_admissible_flag: 0,
        creator_royalty_pubkey: [0; 32],
        royalty_bps: 0,
        bump: 0,
        w_mat_root: [0; 32],
        h_mat_root: [0; 32],
        case_a_len: 0,
        scale_mode: 0,
        scale_shift_s: 0,
    })
}

// A local snapshot of the three records the client would otherwise fetch over RPC.
fn snapshot(keys: &OperatorKeys, bonded_amount: u64, model: ModelRecord) -> OperatorChainState {
    let operator = keys.operator_address().to_bytes();
    OperatorChainState {
        model,
        identity: OperatorNodeIdentity {
            operator,
            operator_id: keys.operator_id().0,
            ed448_pk: keys.ed448_verifying_key().0,
            x448_pk: keys.x448_public_key().0,
            pq_root: keys.pq_root,
            mldsa44_pk_hash: keys.mldsa44_pk_hash(),
            verified: 1,
            bump: 0,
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
            vault: [0; 32],
            bonded_amount,
            unbonding_amount: 0,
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
            active: 1,
            bump: 0,
            vault_bump: 0,
            last_clean_epoch: 0,
        },
    }
}

fn run(seed: u16) -> Result<Value, DiscoveryError> {
    let model = publish_model()?;
    let mut directory = WorkerClusterDirectory::new(
        [7; 32],
        [9; 32],
        model.model_id,
        model.ptq1_merkle_root,
        100,
    );
    let mut records = Vec::new();
    let mut adverts = Vec::new();
    for (name, bond, offers) in [
        (
            "cedar",
            300,
            &[("cedar", LAYERS, 6), ("cedar-mini", 1, 1)][..],
        ),
        ("maple", 100, &[("maple", LAYERS, 4)][..]),
    ] {
        let keys = derive_operator_keys(&sha256(&[b"lab/market/operator/", name.as_bytes()]));
        let state = snapshot(&keys, bond, model);
        for &(host, count, price) in offers {
            let payload = WorkerAdvertPayload {
                cluster_genesis: directory.cluster_genesis,
                program_id: directory.program_id,
                operator_pubkey: state.identity.operator,
                endpoint_url: format!("https://{host}.test"),
                model_id: model.model_id,
                manifest_root: model.ptq1_merkle_root,
                hosted_layers: HostedLayers::full_range(count),
                col_shard_assignment: None,
                min_unit_price: price,
                max_packed_rows: 8,
                load_permille: 200,
                announced_slot: SLOT,
            };
            let advert = SignedWorkerAdvert::sign(payload, &keys.ed448, &keys.mldsa44)?;
            directory.ingest_verified(&advert, &state, SLOT)?;
            adverts.push(SignedWorkerAdvertJson::from(&advert));
        }
        records.push(state);
    }

    let ranked = directory.ranked_workers();
    let admitted = ranked.len();
    let eligible = ranked
        .iter()
        .filter(|w| w.require_layers(0, LAYERS).is_ok())
        .count();
    let cheapest = ranked.first().ok_or(DiscoveryError::NoHealthyWorker)?;
    let filter_detail = format!(
        "{} offers a unit price of {} but covers only {} of {} layers. {eligible} endpoints cover both.",
        cheapest.endpoint, cheapest.effective_price, cheapest.advert.payload.hosted_layers.max_layer_count(), LAYERS
    );

    let client = sha256(&[b"lab/market/client/", &seed.to_le_bytes()]);
    let request = Some((0, LAYERS));
    let primary = directory.select_primary_hosting(&client, 0, request)?;
    let operator = primary.operator;
    let endpoint = primary.endpoint.clone();
    let price = primary.effective_price;
    let total: u64 = records.iter().map(|r| r.bond.bonded_amount).sum();
    let draw_detail = format!(
        "Seed {seed} selects {endpoint} at {price} per unit. Its operator holds {} of {total} bond units. Price and load rank endpoints within each operator.",
        primary.bonded_amount
    );

    let state = records
        .iter_mut()
        .find(|r| r.identity.operator == operator)
        .ok_or(DiscoveryError::OperatorMismatch)?;
    state.bond.unbonding_amount = state.bond.bonded_amount;
    state.bond.unbond_requested_slot = SLOT + 1;
    match directory.revalidate_operator(&operator, state, SLOT + 1) {
        Err(DiscoveryError::OperatorInactiveOrUnbonding) => {}
        Err(err) => return Err(err),
        Ok(()) => {
            return Err(DiscoveryError::Malformed(
                "unbonding operator still eligible",
            ))
        }
    }
    let alternate = directory.select_primary_hosting(&client, 0, request)?;
    if alternate.operator == operator {
        return Err(DiscoveryError::OperatorMismatch);
    }

    Ok(json!({
        "title": "Find a worker for both layers",
        "manifest_root_hex": super::hex(&model.ptq1_merkle_root),
        "adverts": adverts,
        "primary": endpoint, "alternate": alternate.endpoint,
        "profile": "Local discovery · DRGWADV1 · Ed448 + ML-DSA-44",
        "steps": [
            {"role": "Model publisher", "action": "Commit the model", "detail": format!(
                "Two {} × {} PTQ1 matrices give model {} a manifest root beginning {}.",
                model.dim_k, model.dim_n, model.model_id, super::hex(&model.ptq1_merkle_root[..8])
            )},
            {"role": "Operators", "action": "Sign offers", "detail": format!(
                "Cedar and Maple sign {admitted} offers. The directory checks both signatures, the model root, identity, bond and slot for each."
            )},
            {"role": "Client", "action": "Require both layers", "detail": filter_detail},
            {"role": "Client", "action": "Draw by operator bond", "detail": draw_detail},
            {"role": "Client", "action": "Recheck and reroute", "detail": format!(
                "One slot later the selected operator starts unbonding. The directory drops its endpoints. The same draw now selects {} at {} per unit.",
                alternate.endpoint, alternate.effective_price
            )}
        ],
        "metrics": [
            {"label": "Eligible endpoints", "value": format!("{eligible} of {admitted}")},
            {"label": "Primary", "value": endpoint},
            {"label": "Alternate", "value": alternate.endpoint}
        ],
        "scope": "The lab uses public demo keys and simulated chain records. Live clients need current chain data and must check that workers serve the advertised layers correctly. No network request, inference or payment occurs."
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn market_filters_partial_workers_and_replaces_unbonding_operator() {
        let (status, report) =
            super::super::route_waiting("POST", "/v1/lab/market/run", br#"{"seed":7}"#);
        assert_eq!(status, 200, "{report}");
        let metrics = &report["metrics"];
        assert_eq!(report["adverts"].as_array().unwrap().len(), 3);
        assert_eq!(report["adverts"][0]["manifest_root_hex"], report["manifest_root_hex"]);
        assert_eq!(metrics[0]["value"], "2 of 3");
        let mut pair = [
            metrics[1]["value"].as_str().unwrap(),
            metrics[2]["value"].as_str().unwrap(),
        ];
        pair.sort_unstable();
        assert_eq!(pair, ["https://cedar.test", "https://maple.test"]);
        assert_eq!(report["steps"], run(7).unwrap()["steps"]);
    }

    #[test]
    fn market_rejects_invalid_seeds() {
        for seed in [json!(-1), json!(65536), json!("7"), json!(1.5)] {
            assert_eq!(handle_run(&json!({"seed":seed})).0, 400);
        }
    }
}
