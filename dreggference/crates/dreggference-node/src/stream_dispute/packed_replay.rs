//! Recompute a DPW1 packed answer after the buyer leaves. Use public model
//! data and ciphertexts only. No sketch supplier, client secret, or worker
//! defense is required for this check.

use super::{
    build_y58_tree, IntWeight, KskUpload, PackedStreamBatchQuery, PackedStreamResponse,
    StreamParams,
};
use dark_pouw::stream_reinspire::{PackedStreamServerLayer, Q_STREAM};

/// Test an already authenticated DRGPKEV1 capture against an independently
/// pinned matrix, CRS and registration geometry. The caller must first check
/// QAUTH, worker and PQ signatures, layer identity and both response roots.
///
/// DRGPKEV1 omits the request's row offset. Return the first compatible
/// offset, or None when the signed answer disagrees at every legal offset.
/// A match is a possible explanation, never proof of the actual offset.
/// A disagreement is a diagnostic, not a bond verdict or payment grant.
/// Unsupported or malformed inputs are errors and must not count as faults.
#[allow(clippy::too_many_arguments)]
pub fn replay_packed_capture(
    iw: &IntWeight,
    params: &StreamParams,
    crs: &[u8; 32],
    packed_rows: usize,
    block_cols: usize,
    query: &PackedStreamBatchQuery,
    ksk: &KskUpload,
    response: &PackedStreamResponse,
) -> Result<Option<usize>, String> {
    let active = query.packed_rows;
    if !matches!(packed_rows, 1 | 2 | 4 | 8)
        || active == 0
        || active > packed_rows
        || block_cols == 0
        || block_cols != query.block_cols
        || block_cols > params.n / packed_rows
        || query.ring_n != params.n
        || query.k_tiles != iw.k.div_ceil(block_cols)
        || iw.k == 0
        || iw.n == 0
        || iw.k != query.k
        || iw.k.checked_mul(iw.n) != Some(iw.w.len())
        || iw.n != iw.col_scale.len()
        || active.checked_mul(iw.k) != Some(query.b_packed.len())
        || active != response.packed_rows
        || iw.n != response.n_cols
        || active.checked_mul(iw.n) != Some(response.b_star.len())
        || response.b_star.iter().any(|&v| v >= Q_STREAM)
        || ksk.b.len() != params.ell
        || ksk
            .b
            .iter()
            .any(|p| p.len() != params.n || p.iter().any(|&v| v >= Q_STREAM))
    {
        return Err("invalid packed evidence dimensions or residues".into());
    }
    if query.dispute58_query_root().is_none() {
        return Err("noncanonical packed query".into());
    }
    // Reuse the KSK preprocessing across all hypotheses. A fresh full
    // per-row Merkle tree of every H column would cost O(R*N*ell*n).
    let (server, _) =
        PackedStreamServerLayer::setup(params, crs, query.layer, iw, packed_rows, block_cols)
            .map_err(|e| format!("replay setup: {e:?}"))?;
    let prepared = server
        .prestage_mask(iw, ksk)
        .map_err(|e| format!("replay mask: {e:?}"))?;
    for offset in 0..=packed_rows - active {
        let (computed, scan) = server
            .apply_prestaged_scan_slice(iw, query, &prepared, offset)
            .ok_or("cannot replay the captured packed slice")?;
        if computed.b_star != response.b_star {
            continue;
        }
        // The packed GPU wire carries the D58 batch root. ScanRecord::root
        // commits a different chunk format and cannot be compared directly.
        let y_root = build_y58_tree(scan.y()).ok_or("invalid replayed Y")?.root();
        if y_root == response.y_root {
            return Ok(Some(offset));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        slot_clock::SlotClock,
        verified_receipt::{ReceiptExpectation, VerifiedReceipt},
        worker_ed448::{WorkerQueryAuth, WorkerStreamReceipt},
    };
    use dark_pouw::{
        stream_reinspire::{default_packed_block_cols, ksk_upload_dispute58_root, StreamSession},
        xof::SeedSource,
    };
    use dregg_id::ed448::{Ed448Signature, Ed448SigningKey};
    use dreggference_wire::pq_receipt::PqAttestation;

    #[test]
    fn signed_slice_replays_after_departure_and_distinguishes_supplier() {
        let params = StreamParams::insecure_test(128);
        let crs = [23; 32];
        let rows = 4;
        let layer = 42;
        let ptq = super::super::tests::make_real_ptq1_worker(128, 128, 0x6B72);
        let iw = ptq.to_int_weight("challenge").unwrap();
        let cols = default_packed_block_cols(params.n, iw.k, rows).unwrap();
        let (server, _) =
            PackedStreamServerLayer::setup(&params, &crs, layer, &iw, rows, cols).unwrap();
        let worker = Ed448SigningKey::from_seed([0x52; 57]);
        let wrong = Ed448SigningKey::from_seed([0x53; 57]);
        let client = Ed448SigningKey::from_seed([0x41; 57]);
        let (query, ksk, answer, auth) = {
            let session = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy).unwrap();
            let (query, _) = session
                .query_packed_slice_i16(&server.public, &vec![1; iw.k], 2, 1)
                .unwrap();
            let ksk = session.upload()[0].clone();
            let pre = server.prestage_mask(&iw, &ksk).unwrap();
            let (mut response, scan) = server
                .apply_prestaged_scan_slice(&iw, &query, &pre, 2)
                .unwrap();
            response.y_root = build_y58_tree(scan.y()).unwrap().root();
            let auth = WorkerQueryAuth::sign(
                [13; 32],
                4,
                query.dispute58_query_root().unwrap(),
                ksk_upload_dispute58_root(std::slice::from_ref(&ksk)).unwrap(),
                400,
                2,
                &client,
            );
            assert_eq!(session.sk_reads(), 0);
            (query, ksk, response, auth)
        };
        drop(server);
        let expected = ReceiptExpectation {
            expected_worker_pk: worker.verifying_key().0,
            expected_model_id: 3,
            expected_matrix_idx: layer as u32,
            expected_m_rows: 1,
            non_zero_mldsa44_pin: crate::receipt_pq::ReceiptPqKey::from_ed448(&worker).pk_hash(),
            max_slot_skew: 8,
        };
        let signed = |response: &PackedStreamResponse, signer: &Ed448SigningKey| {
            WorkerStreamReceipt {
                channel: auth.channel,
                worker: signer.verifying_key(),
                model_id: 3,
                matrix_idx: layer as u32,
                m_rows: 1,
                seq: auth.seq,
                issued_slot: 401,
                query_root: auth.query_root,
                ksk_root: auth.ksk_root,
                y_root: response.y_root,
                b_star_root: response.dispute58_b_star_root().unwrap(),
                fee: auth.fee,
                signature: Ed448Signature([0; 114]),
                pq: PqAttestation::UNSIGNED,
            }
            .sign_with(signer, &crate::receipt_pq::ReceiptPqKey::from_ed448(signer))
        };
        let check = |response: &PackedStreamResponse, signer: &Ed448SigningKey| {
            VerifiedReceipt::verify(
                &signed(response, signer),
                expected,
                &auth,
                response,
                &SlotClock::manual(402),
            )
            .map_err(|e| e.to_string())?;
            replay_packed_capture(&iw, &params, &crs, rows, cols, &query, &ksk, response)
        };
        assert_eq!(check(&answer, &worker).unwrap(), Some(2));
        assert!(check(&answer, &wrong).is_err());
        let mut lie = answer.clone();
        lie.b_star[1] = (lie.b_star[1] + 1) % Q_STREAM;
        assert_eq!(check(&lie, &worker).unwrap(), None);
        let mut changed_y = answer.clone();
        changed_y.y_root[0] ^= 1;
        assert_eq!(check(&changed_y, &worker).unwrap(), None);
        assert!(
            replay_packed_capture(&iw, &params, &crs, rows, cols + 1, &query, &ksk, &answer)
                .is_err()
        );
    }
}

/// Offline opening material for a legacy v1, full-width packed matrix.
/// Caller pins the model commitments, operator account and both client
/// identities from the original agreement. A partial slice cannot be mapped
/// into this case because its offset is absent from the signed statement.
/// Neither the operator's bond nor an active court window is established.
/// A live host must still check registry bindings and accept the PQ job.
#[allow(clippy::too_many_arguments)]
pub fn prepare_packed_bond_cell(
    checked: &crate::verified_receipt::VerifiedReceipt,
    model: &super::PackedModelCommitments,
    identity: &dreggference_wire::ed448_slash::OperatorNodeIdentity,
    client_ed25519: &[u8; 32],
    court_auth: &super::SignedStreamQueryAuth,
    auth: &crate::worker_ed448::WorkerQueryAuth,
    query: &PackedStreamBatchQuery,
    ksk: &KskUpload,
    response: &PackedStreamResponse,
) -> Result<Option<super::OpenBondDisputeArgs>, String> {
    let receipt = checked
        .as_ed448()
        .ok_or("expected a packed worker receipt")?;
    if identity.verified != 1
        || identity.ed448_pk != receipt.worker.0
        || identity.mldsa44_pk_hash != receipt.mldsa44_pk_hash()
        || identity.operator_id != super::OperatorId::derive(&receipt.worker, &identity.pq_root).0
    {
        return Err("operator identity differs from the verified receipt".into());
    }
    if !court_auth.verify()
        || !auth.verify()
        || &court_auth.client_pubkey != client_ed25519
        || court_auth.message() != auth.message()
        || receipt.channel != auth.channel
        || receipt.seq != auth.seq
        || receipt.fee != auth.fee
        || receipt.issued_slot < auth.min_slot
        || receipt.query_root != auth.query_root
        || receipt.ksk_root != auth.ksk_root
        || query.dispute58_query_root() != Some(auth.query_root)
        || super::ksk_upload_dispute58_root(std::slice::from_ref(ksk)) != Some(auth.ksk_root)
    {
        return Err("bond opening requires matching client authorizations and query".into());
    }
    if query.layer != u64::from(receipt.matrix_idx)
        || query.packed_rows != receipt.m_rows as usize
        || model.packed_rows != query.packed_rows
        || model.block_cols != query.block_cols
        || model.dim_k != query.k
        || model.dim_n != response.n_cols
        || query.block_cols == 0
        || query.k_tiles != query.k.div_ceil(query.block_cols)
        || response.packed_rows != query.packed_rows
        || receipt.y_root != response.y_root
        || query.packed_rows.checked_mul(query.k) != Some(query.b_packed.len())
        || response.packed_rows.checked_mul(response.n_cols) != Some(response.b_star.len())
        || ksk.b.len().checked_mul(query.ring_n) != Some(model.case_a_len)
        || ksk.b.iter().any(|p| p.len() != query.ring_n)
    {
        return Err("expected full registered packing geometry and matching Y".into());
    }
    let b = response
        .dispute58_b_star_tree()
        .ok_or("invalid packed b* tree")?;
    if b.root() != receipt.b_star_root {
        return Err("response differs from verified receipt".into());
    }
    let challenger = super::PackedStreamDisputeChallenger::new(model, query, ksk, response)?;
    // A failing private sketch can implicate the sketch supplier. Only
    // public recomputation of an actual disagreeing cell warrants a case.
    let Some((row, col)) = challenger.locate_bad_cell() else {
        return Ok(None);
    };
    let cell = row * model.dim_n + col;
    let args = super::OpenBondDisputeArgs::from_worker_receipt(
        receipt.court_body(),
        identity.operator,
        court_auth.client_pubkey,
        court_auth.min_slot,
        None,
        None,
        Some((
            row as u32,
            col as u32,
            response.b_star[cell],
            b.prove_bytes(cell),
        )),
    );
    if args.receipt_digest(super::sha256) != checked.digest()
        || args.qauth_message() != court_auth.message()
    {
        return Err("court opening changed the authorized statement".into());
    }
    Ok(Some(args))
}

#[test]
fn departing_buyer_leaves_a_bond_opening_only_for_a_recomputed_wrong_answer() {
    use crate::{
        receipt_pq::ReceiptPqKey,
        slot_clock::SlotClock,
        verified_receipt::{ReceiptExpectation, VerifiedReceipt},
        worker_ed448::{WorkerQueryAuth, WorkerStreamReceipt},
    };
    use dark_pouw::{
        stream_reinspire::{default_packed_block_cols, StreamSession},
        xof::SeedSource,
    };
    use dregg_id::ed448::{Ed448Signature, Ed448SigningKey};
    use dreggference_wire::{ed448_slash::OperatorNodeIdentity, pq_receipt::PqAttestation};

    let params = StreamParams::insecure_test(128);
    let crs = [5; 32];
    let rows = 2usize;
    let ptq = super::tests::make_real_ptq1_worker(128, 128, 0x2DDE);
    let iw = ptq.to_int_weight("registered").unwrap();
    let block = default_packed_block_cols(params.n, iw.k, rows).unwrap();
    let model = super::PackedModelCommitments::from_ptq1_packed(
        ptq.weight_tiles(),
        iw.k,
        iw.n,
        &iw,
        &params,
        &crs,
        7,
        rows,
        block,
    )
    .unwrap();
    let (query, ksk, auth, permit, client_pin) = {
        let (server, _) =
            PackedStreamServerLayer::setup(&params, &crs, 7, &iw, rows, block).unwrap();
        let session = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy).unwrap();
        let (query, _) = session
            .query_packed_rows_i16(&server.public, &vec![1; rows * iw.k], rows)
            .unwrap();
        let ksk = session.upload()[0].clone();
        let client = Ed448SigningKey::from_seed([61; 57]);
        let court_key = super::SigningKey::from_bytes(&[62; 32]);
        let q = query.dispute58_query_root().unwrap();
        let k = super::ksk_upload_dispute58_root(std::slice::from_ref(&ksk)).unwrap();
        let auth = WorkerQueryAuth::sign([1; 32], 8, q, k, 200, 3, &client);
        let signed = super::SignedStreamQueryAuth::sign_roots(
            auth.channel,
            auth.seq,
            q,
            k,
            200,
            3,
            &court_key,
        );
        (
            query,
            ksk,
            auth,
            signed.to_bytes(),
            court_key.verifying_key().to_bytes(),
        )
    };
    let permit = super::SignedStreamQueryAuth::from_bytes(&permit).unwrap();
    let (server, _) = PackedStreamServerLayer::setup(&params, &crs, 7, &iw, rows, block).unwrap();
    let (mut response, record, _) = server.respond_packed_rows(&iw, &query, &ksk).unwrap();
    response.y_root = build_y58_tree(record.y()).unwrap().root();
    let worker = Ed448SigningKey::from_seed([67; 57]);
    let pq = ReceiptPqKey::from_ed448(&worker);
    let vk = worker.verifying_key();
    let root = [70; 32];
    let identity = OperatorNodeIdentity {
        operator: [8; 32],
        operator_id: super::OperatorId::derive(&vk, &root).0,
        ed448_pk: vk.0,
        x448_pk: [0; 56],
        pq_root: root,
        verified: 1,
        bump: 4,
        mldsa44_pk_hash: pq.pk_hash(),
        prev_operator_id: [0; 32],
        prev_ed448_pk: [0; 57],
        prev_pq_root: [0; 32],
        prev_mldsa44_pk_hash: [0; 32],
        rotated_at_slot: 0,
        prev_valid_until_slot: 0,
        generation: 0,
    };
    let check = |resp: &PackedStreamResponse| {
        let rc = WorkerStreamReceipt {
            channel: auth.channel,
            worker: vk,
            model_id: 9,
            matrix_idx: 7,
            m_rows: rows as u32,
            seq: auth.seq,
            issued_slot: 201,
            query_root: auth.query_root,
            ksk_root: auth.ksk_root,
            y_root: resp.y_root,
            b_star_root: resp.dispute58_b_star_root().unwrap(),
            fee: auth.fee,
            signature: Ed448Signature([0; 114]),
            pq: PqAttestation::UNSIGNED,
        }
        .sign_with(&worker, &pq);
        let pin = ReceiptExpectation {
            expected_worker_pk: vk.0,
            expected_model_id: 9,
            expected_matrix_idx: 7,
            expected_m_rows: rows as u32,
            non_zero_mldsa44_pin: pq.pk_hash(),
            max_slot_skew: 4,
        };
        VerifiedReceipt::verify(&rc, pin, &auth, resp, &SlotClock::manual(202)).unwrap()
    };
    // A false negative by a sketch supplier is insufficient grounds for an opening.
    assert!(prepare_packed_bond_cell(
        &check(&response),
        &model,
        &identity,
        &client_pin,
        &permit,
        &auth,
        &query,
        &ksk,
        &response
    )
    .unwrap()
    .is_none());
    let mut lie = response.clone();
    lie.b_star[iw.n + 17] = (lie.b_star[iw.n + 17] + 1) % Q_STREAM;
    let checked = check(&lie);
    let opening = |identity, permit, response| {
        prepare_packed_bond_cell(
            &checked,
            &model,
            identity,
            &client_pin,
            permit,
            &auth,
            &query,
            &ksk,
            response,
        )
    };
    let args = opening(&identity, &permit, &lie).unwrap().unwrap();
    let (row, col, value, _) = args.b_star_opening.unwrap();
    assert_eq!((row, col, value), (1, 17, lie.b_star[iw.n + 17]));
    let mut other = identity;
    other.mldsa44_pk_hash[0] ^= 1;
    assert!(opening(&other, &permit, &lie).is_err());
    let mut changed = permit;
    changed.signature[0] ^= 1;
    assert!(opening(&identity, &changed, &lie).is_err());
    assert!(opening(&identity, &permit, &response).is_err());
}
