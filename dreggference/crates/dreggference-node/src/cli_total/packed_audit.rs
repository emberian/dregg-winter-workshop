//! Verify a captured DPW answer without a wallet, client process or worker.
//! A signed encrypted projection is a different claim from an incorrect
//! projection, payment, or a deployment-authorized court submission.
use super::{hex_encode, need, BonsaiGgufModel, Flags, SecurityTier, SlotClock};
use crate::verified_receipt::{ReceiptExpectation, VerifiedReceipt};
use crate::worker_ed448::{WorkerQueryAuth, WorkerStreamReceipt};
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, ksk_upload_dispute58_root, KskUpload, PackedStreamBatchQuery,
    PackedStreamResponse,
};
use serde::Deserialize;
use std::{
    collections::BTreeSet,
    fs::File,
    io::Read,
    path::{Path, PathBuf},
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pins {
    worker_ed448: String,
    client_ed448: String,
    mldsa44_pin: String,
    tab: String,
    seq: u64,
    model_id: u64,
    matrix_idx: u32,
    fee: u64,
    min_slot: u64,
    observed_slot: u64,
    expiry_slot: u64,
    max_slot_skew: u64,
    security: u32,
    packed_rows: usize,
    active_rows: u32,
    k: usize,
    n_cols: usize,
    crs_seed: Option<String>,
    include_mtp: Option<bool>,
    stream_lm_head: Option<bool>,
}

/// Only the canonical signed wires are authoritative. Check redundant export
/// fields for consistency. The reporter's rejection reason and connection-local
/// group ID are unsigned and play no part in any result.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    format: String,
    #[serde(rename = "gid")]
    _gid: u64,
    #[serde(rename = "reject")]
    _reject: String,
    layer_idx: u64,
    worker_hex: String,
    channel_hex: String,
    seq: u64,
    issued_slot: u64,
    fee: u64,
    y_root_hex: String,
    b_star_root_hex: String,
    receipt_digest_hex: String,
    receipt_wire_hex: String,
    qauth_wire_hex: String,
    query_wire_hex: String,
    ksk_wire_hex: String,
    response_wire_hex: String,
}

fn bytes(hex: &str) -> Result<Vec<u8>, String> {
    if hex.len() % 2 != 0 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("invalid byte encoding".into());
    }
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).map_err(|_| "invalid byte encoding".into()))
        .collect()
}

fn key<const N: usize>(hex: &str) -> Result<[u8; N], String> {
    if hex.len() != N * 2 {
        return Err(format!("expected a {N}-byte pin"));
    }
    bytes(hex)?.try_into().map_err(|_| "bad pin".into())
}

fn read<T: serde::de::DeserializeOwned>(path: &Path, limit: u64) -> Result<T, String> {
    let mut data = Vec::new();
    let f = File::open(path).map_err(|_| "cannot open audit input")?;
    if !f
        .metadata()
        .map_err(|_| "cannot inspect audit input")?
        .is_file()
    {
        return Err("expected a regular audit input".into());
    }
    f.take(limit + 1)
        .read_to_end(&mut data)
        .map_err(|_| "cannot read audit input")?;
    if data.len() as u64 > limit {
        return Err("oversized audit input".into());
    }
    serde_json::from_slice(&data).map_err(|e| {
        format!(
            "invalid audit input at line {} column {}",
            e.line(),
            e.column()
        )
    })
}

/// Authenticated query, response and receipt. No payment or operator authority.
pub struct CheckedCapture {
    pins: Pins,
    checked: VerifiedReceipt,
    auth: WorkerQueryAuth,
    query: PackedStreamBatchQuery,
    ksk: KskUpload,
    response: PackedStreamResponse,
}

impl CheckedCapture {
    /// Identify this capture when looking up the independently retained court authorization.
    pub fn digest(&self) -> [u8; 32] {
        self.checked.digest()
    }

    /// Prepare a single-matrix full-width local challenge. Supply independently
    /// authenticated operator and model records, and the Ed25519 authorization
    /// retained by the client. The Ed448 authorization alone cannot open a case.
    pub fn prepare_bond_cell(
        &self,
        model: &crate::stream_dispute::PackedModelCommitments,
        identity: &dreggference_wire::ed448_slash::OperatorNodeIdentity,
        client_ed25519: &[u8; 32],
        court_auth: &crate::stream_dispute::SignedStreamQueryAuth,
    ) -> Result<Option<dreggference_wire::receipt::OpenBondDisputeArgs>, String> {
        if self.query.packed_rows != self.pins.packed_rows {
            return Err("cannot prepare a partial-width opening without its row offset".into());
        }
        crate::stream_dispute::prepare_packed_bond_cell(
            &self.checked,
            model,
            identity,
            client_ed25519,
            court_auth,
            &self.auth,
            &self.query,
            &self.ksk,
            &self.response,
        )
    }
}

fn authenticate(p: Pins, r: &Record) -> Result<CheckedCapture, String> {
    if r.format != "DRGPKEV1" {
        return Err("expected packed DRGPKEV1 evidence".into());
    }
    let auth =
        WorkerQueryAuth::from_bytes(&bytes(&r.qauth_wire_hex)?).ok_or("invalid Ed448 QAUTH")?;
    let receipt = WorkerStreamReceipt::from_bytes(&bytes(&r.receipt_wire_hex)?)
        .ok_or("invalid worker receipt")?;
    let tab = key::<32>(&p.tab)?;
    if tab == [0; 32]
        || auth.channel != tab
        || auth.client_pubkey.0 != key::<57>(&p.client_ed448)?
        || auth.seq != p.seq
        || auth.min_slot != p.min_slot
        || p.fee == 0
        || auth.fee != p.fee
        || p.observed_slot < p.min_slot
        || p.observed_slot >= p.expiry_slot
        || receipt.issued_slot >= p.expiry_slot
    {
        return Err("wrong client, escrow, query, price or service window".into());
    }
    if r.layer_idx != u64::from(p.matrix_idx)
        || r.seq != receipt.seq
        || r.fee != receipt.fee
        || r.issued_slot != receipt.issued_slot
        || r.worker_hex != hex_encode(&receipt.worker.0)
        || r.channel_hex != hex_encode(&receipt.channel)
        || r.y_root_hex != hex_encode(&receipt.y_root)
        || r.b_star_root_hex != hex_encode(&receipt.b_star_root)
        || r.receipt_digest_hex != hex_encode(&receipt.digest())
    {
        return Err("summary differs from signed receipt".into());
    }
    let params = SecurityTier::parse_bits(p.security)
        .map_err(|e| e.to_string())?
        .stream_profile()
        .params();
    if p.active_rows == 0
        || p.active_rows as usize > p.packed_rows
        || !matches!(p.packed_rows, 1 | 2 | 4 | 8)
        || p.k == 0
        || p.n_cols == 0
    {
        return Err("invalid expected packed shape".into());
    }
    let block =
        default_packed_block_cols(params.n, p.k, p.packed_rows).ok_or("invalid packing width")?;
    let qbytes = bytes(&r.query_wire_hex)?;
    let query = PackedStreamBatchQuery::from_bytes(&qbytes).ok_or("invalid packed query")?;
    let kb = bytes(&r.ksk_wire_hex)?;
    let ksk = KskUpload::from_bytes(&kb, &params).ok_or("invalid packed KSK")?;
    let rb = bytes(&r.response_wire_hex)?;
    let response = PackedStreamResponse::from_bytes(&rb).ok_or("invalid packed response")?;
    if query.layer != r.layer_idx
        || query.ring_n != params.n
        || query.block_cols != block
        || query.k != p.k
        || query.k_tiles != p.k.div_ceil(block)
        || query.packed_rows != p.active_rows as usize
        || response.packed_rows != query.packed_rows
        || response.n_cols != p.n_cols
        || query.to_bytes() != qbytes
        || response.to_bytes() != rb
        || ksk.to_bytes(&params) != kb
        || query.dispute58_query_root() != Some(auth.query_root)
        || ksk_upload_dispute58_root(std::slice::from_ref(&ksk)) != Some(auth.ksk_root)
    {
        return Err("packed dimensions, encoding or signed input roots differ".into());
    }
    let expected = ReceiptExpectation {
        expected_worker_pk: key::<57>(&p.worker_ed448)?,
        expected_model_id: p.model_id,
        expected_matrix_idx: p.matrix_idx,
        expected_m_rows: p.active_rows,
        non_zero_mldsa44_pin: key::<32>(&p.mldsa44_pin)?,
        max_slot_skew: p.max_slot_skew,
    };
    let checked = VerifiedReceipt::verify(
        &receipt,
        expected,
        &auth,
        &response,
        &SlotClock::manual(p.observed_slot),
    )
    .map_err(|e| e.to_string())?;
    Ok(CheckedCapture {
        pins: p,
        checked,
        auth,
        query,
        ksk,
        response,
    })
}

fn report(
    capture: &CheckedCapture,
    model: Option<&BonsaiGgufModel>,
) -> Result<serde_json::Value, String> {
    let p = &capture.pins;
    let replay = if let Some(model) = model {
        let params = SecurityTier::parse_bits(p.security)
            .map_err(|e| e.to_string())?
            .stream_profile()
            .params();
        let weights = model.worker_weights(
            p.include_mtp.ok_or("missing include_mtp")?,
            p.stream_lm_head.ok_or("missing stream_lm_head")?,
        );
        let weight = weights
            .get(p.matrix_idx as usize)
            .ok_or("matrix outside pinned manifest")?;
        if weight.k != p.k || weight.n != p.n_cols {
            return Err("trusted matrix shape differs".into());
        }
        let crs = key::<32>(p.crs_seed.as_deref().ok_or("missing crs_seed")?)?;
        let iw = weight
            .to_col_max_norm7_int_weight()
            .map_err(|e| e.to_string())?;
        let position=crate::stream_dispute::replay_packed_capture(
            &iw, &params, &crs, p.packed_rows, capture.query.block_cols,
            &capture.query, &capture.ksk, &capture.response,
        )?.ok_or("signed answer differs at every tested offset for the supplied model and CRS; review configuration before any challenge")?;
        serde_json::json!({"matching_offset": position})
    } else {
        serde_json::Value::Null
    };
    Ok(
        serde_json::json!({"receipt":hex_encode(&capture.digest()),"seq":p.seq,"matrix":p.matrix_idx,"model_replay":replay}),
    )
}

/// Authenticate an exported DRGPKEV1 array against separate trusted buyer records.
/// The observed slots come from the original purchase, not the time of audit.
pub fn read_verified(evidence: &Path, pins: &Path) -> Result<Vec<CheckedCapture>, String> {
    let pins: Vec<Pins> = read(pins, 1 << 20)?;
    let records: Vec<Record> = read(evidence, 64 << 20)?;
    if pins.is_empty() || pins.len() != records.len() {
        return Err("expected one independent pin set for each captured reply".into());
    }
    let mut seen = BTreeSet::new();
    let mut results = Vec::new();
    for (i, (pin, record)) in pins.into_iter().zip(&records).enumerate() {
        if !seen.insert((key::<32>(&pin.tab)?, pin.seq)) {
            return Err("repeated escrow sequence".into());
        }
        results.push(authenticate(pin, record).map_err(|e| format!("capture {i}: {e}"))?);
    }
    Ok(results)
}

pub(super) fn run(mut args: Flags) -> Result<(), String> {
    let (mut evidence, mut pins, mut gguf) = (None, None, None);
    while let Some(flag) = args.next() {
        let slot = match flag.as_str() {
            "--evidence" => &mut evidence,
            "--pins" => &mut pins,
            "--gguf" => &mut gguf,
            _ => return Err("expected --evidence FILE --pins FILE [--gguf TRUSTED_FILE]".into()),
        };
        if slot.replace(PathBuf::from(args.value(&flag)?)).is_some() {
            return Err("duplicate audit flag".into());
        }
    }
    let captures = read_verified(&need(evidence, "--evidence")?, &need(pins, "--pins")?)?;
    let model = gguf
        .map(|path| BonsaiGgufModel::load(&path, false))
        .transpose()
        .map_err(|e| e.to_string())?;
    let results = captures
        .iter()
        .enumerate()
        .map(|(i, c)| report(c, model.as_ref()).map_err(|e| format!("capture {i}: {e}")))
        .collect::<Result<Vec<_>, _>>()?;
    println!(
        "{}",
        serde_json::json!({"verified":"Ed448 client QAUTH and Ed448 + ML-DSA-44 worker receipt",
        "scope":"Offline ciphertext evidence only. No deployment binding, Ed25519 court authorization, payment check or verdict.",
        "records":results})
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dpw_packed_gpu::DpwPackedGpuSlashEvidence;
    use dark_pouw::stream_reinspire::{StreamParams, StreamReject};
    use dregg_id::ed448::{Ed448Signature, Ed448SigningKey};
    use dreggference_wire::pq_receipt::PqAttestation;
    use serde_json::{json, Value};

    fn signed(
        query: PackedStreamBatchQuery,
        ksk: KskUpload,
        response: PackedStreamResponse,
    ) -> DpwPackedGpuSlashEvidence {
        let client = Ed448SigningKey::from_seed([10; 57]);
        let worker = Ed448SigningKey::from_seed([11; 57]);
        let qauth = WorkerQueryAuth::sign(
            [9; 32],
            1,
            query.dispute58_query_root().unwrap(),
            ksk_upload_dispute58_root(std::slice::from_ref(&ksk)).unwrap(),
            400,
            2,
            &client,
        );
        let receipt = WorkerStreamReceipt {
            channel: qauth.channel,
            worker: worker.verifying_key(),
            model_id: 3,
            matrix_idx: query.layer as u32,
            m_rows: query.packed_rows as u32,
            seq: qauth.seq,
            issued_slot: 401,
            query_root: qauth.query_root,
            ksk_root: qauth.ksk_root,
            y_root: response.y_root,
            b_star_root: response.dispute58_b_star_root().unwrap(),
            fee: qauth.fee,
            signature: Ed448Signature([0; 114]),
            pq: PqAttestation::UNSIGNED,
        }
        .sign(&worker);
        DpwPackedGpuSlashEvidence {
            gid: 1,
            layer_idx: query.layer,
            query,
            ksk,
            response,
            qauth,
            receipt,
            reject: StreamReject::Direct,
        }
    }

    fn pins(k: usize, n_cols: usize) -> Value {
        let client = Ed448SigningKey::from_seed([10; 57]);
        let worker = Ed448SigningKey::from_seed([11; 57]);
        json!({"tab":hex_encode(&[9;32]),"seq":1,"model_id":3,"matrix_idx":0,"fee":2,
            "client_ed448":hex_encode(&client.verifying_key().0),
            "worker_ed448":hex_encode(&worker.verifying_key().0),
            "mldsa44_pin":hex_encode(&crate::receipt_pq::ReceiptPqKey::from_ed448(&worker).pk_hash()),
            "min_slot":400,"observed_slot":402,"expiry_slot":500,"max_slot_skew":8,
            "security":80,"packed_rows":4,"active_rows":1,"k":k,"n_cols":n_cols,
            "include_mtp":false,"stream_lm_head":false,"crs_seed":hex_encode(&[23;32])})
    }

    fn settings() -> StreamParams {
        SecurityTier::Everyday80.stream_profile().params()
    }

    #[test]
    fn packed_audit_cli_reads_existing_export_and_rejects_tampering() {
        let params = settings();
        let block = default_packed_block_cols(params.n, 256, 4).unwrap();
        let capture = signed(
            PackedStreamBatchQuery {
                layer: 0,
                packed_rows: 1,
                k: 256,
                block_cols: block,
                ring_n: params.n,
                k_tiles: 256usize.div_ceil(block),
                b_packed: vec![1; 256],
            },
            KskUpload {
                b: vec![vec![0; params.n]; params.ell],
            },
            PackedStreamResponse {
                packed_rows: 1,
                n_cols: 32,
                b_star: vec![5; 32],
                y_root: [43; 32],
            },
        );
        let dir = tempfile::tempdir().unwrap();
        let ev = dir.path().join("capture");
        let expect = dir.path().join("pins");
        super::super::export_packed_gpu_slash_evidence(&ev, &params, &[capture]).unwrap();
        let good = pins(256, 32);
        let raw: Vec<Value> = read(&ev, 1 << 20).unwrap();
        let audit = || {
            super::super::run(
                "bonsai-audit",
                "offline",
                None,
                vec![
                    "--evidence".into(),
                    ev.display().to_string(),
                    "--pins".into(),
                    expect.display().to_string(),
                ],
            )
        };
        let save = |p: &Path, v: &Value| std::fs::write(p, serde_json::to_vec(v).unwrap()).unwrap();
        save(&expect, &json!([good]));
        audit().unwrap();
        for (field, value) in [
            ("fee", json!(9)),
            ("matrix_idx", json!(2)),
            ("seq", json!(2)),
            ("mldsa44_pin", json!("aa".repeat(32))),
            ("client_ed448", json!("bb".repeat(57))),
            ("worker_ed448", json!("cc".repeat(57))),
            ("tab", json!("dd".repeat(32))),
            ("observed_slot", json!(470)),
            ("expiry_slot", json!(401)),
            ("security", json!(128)),
        ] {
            let mut bad = good.clone();
            bad[field] = value;
            save(&expect, &json!([bad]));
            assert!(audit().is_err(), "{field}");
        }
        save(&expect, &json!([good]));
        for field in [
            "receipt_wire_hex",
            "qauth_wire_hex",
            "response_wire_hex",
            "query_wire_hex",
            "ksk_wire_hex",
        ] {
            let mut bad = raw[0].clone();
            let mut payload = bytes(bad[field].as_str().unwrap()).unwrap();
            let last = payload.last_mut().unwrap();
            *last ^= 1;
            bad[field] = json!(hex_encode(&payload));
            save(&ev, &json!([bad]));
            assert!(audit().is_err(), "{field}");
        }
        save(&expect, &json!([good, good]));
        save(&ev, &json!([raw[0], raw[0]]));
        assert!(audit().unwrap_err().contains("repeated"));
    }

    #[test]
    fn packed_audit_replays_real_ciphertexts_and_distinguishes_signed_wrong_answer() {
        use dark_pouw::{
            stream_reinspire::{PackedStreamServerLayer, StreamSession},
            xof::SeedSource,
        };
        use dreggference_wire::col_dispute::dispute58::host::build_y58_tree;
        let params = settings();
        let model = crate::bonsai_engine::tests::synth_bonsai_model(false, &mut 123);
        let iw = model.worker_weights(false, false)[0]
            .to_col_max_norm7_int_weight()
            .unwrap();
        let crs = [23; 32];
        let block = default_packed_block_cols(params.n, iw.k, 4).unwrap();
        let (server, _) = PackedStreamServerLayer::setup(&params, &crs, 0, &iw, 4, block).unwrap();
        let session = StreamSession::new_single(&params, &crs, &SeedSource::OsEntropy).unwrap();
        let (query, _) = session
            .query_packed_slice_i16(&server.public, &vec![1; iw.k], 2, 1)
            .unwrap();
        let ksk = session.upload()[0].clone();
        let mask = server.prestage_mask(&iw, &ksk).unwrap();
        let (mut reply, scan) = server
            .apply_prestaged_scan_slice(&iw, &query, &mask, 2)
            .unwrap();
        reply.y_root = build_y58_tree(scan.y()).unwrap().root();
        drop(session);
        drop(server);
        let pin = serde_json::from_value(pins(iw.k, iw.n)).unwrap();
        let evidence = |reply| {
            serde_json::from_value::<Record>(
                signed(query.clone(), ksk.clone(), reply).to_json(&params),
            )
            .unwrap()
        };
        let honest = evidence(reply.clone());
        let accepted = authenticate(pin, &honest).unwrap();
        let observed = report(&accepted, Some(&model)).unwrap();
        assert_eq!(observed["model_replay"]["matching_offset"], 2);
        reply.b_star[0] ^= 1;
        let changed = evidence(reply);
        let pin = serde_json::from_value(pins(iw.k, iw.n)).unwrap();
        let wrong = authenticate(pin, &changed).unwrap();
        assert!(report(&wrong, None).is_ok());
        assert!(report(&wrong, Some(&model))
            .unwrap_err()
            .contains("every tested offset"));
    }
}
