//! Cold, exact-request checker for one paid R1 encrypted projection.
//! The mandate is authenticated by its caller and must pin `request_sha256`
//! before dispatch. This program establishes only the requested ciphertext
//! service and independently replays the arithmetic with the pinned model.
use dark_pouw::stream_reinspire::{
    KskUpload, PackedStreamBatchQuery, PackedStreamResponse, default_packed_block_cols,
    ksk_upload_dispute58_root,
};
use dreggference_node::{
    inference::SecurityTier,
    paid_service::{PaidModel, config},
    slot_clock::SlotClock,
    stream_dispute::replay_packed_capture,
    verified_receipt::{ReceiptExpectation, VerifiedReceipt},
    worker_ed448::{WorkerQueryAuth, WorkerStreamReceipt},
};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{fs::File, io::Read, path::Path};

const DOMAIN: &[u8] = b"DWW/R1/REQUEST/v1";

#[derive(Deserialize)]
struct Capture {
    qauth_wire_hex: String,
    query_wire_hex: String,
    ksk_wire_hex: String,
}

#[derive(Deserialize)]
struct Reply {
    receipt_wire_hex: String,
    response_wire_hex: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pins {
    request_sha256: String,
    channel: String,
    client_ed448: String,
    worker_ed448: String,
    mldsa44_pin: String,
    seq: u64,
    matrix_idx: u32,
    model_id: u64,
    min_slot: u64,
    observed_slot: u64,
    expiry_slot: u64,
    max_slot_skew: u64,
    security: u32,
    crs_seed: String,
}

fn raw_hex(s: &str, maximum: usize) -> Result<Vec<u8>, String> {
    if s.len() > maximum * 2 || s.len() % 2 != 0 || !s.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("invalid or oversized hex".into());
    }
    s.as_bytes()
        .chunks_exact(2)
        .map(|pair| {
            let pair = std::str::from_utf8(pair).map_err(|_| "invalid hex")?;
            u8::from_str_radix(pair, 16).map_err(|_| "invalid hex".into())
        })
        .collect()
}

fn pin<const N: usize>(s: &str) -> Result<[u8; N], String> {
    raw_hex(s, N)?
        .try_into()
        .map_err(|_| format!("expected {N}-byte pin"))
}

fn read<T: serde::de::DeserializeOwned>(path: &Path, limit: u64) -> Result<T, String> {
    let mut bytes = Vec::new();
    let file = File::open(path).map_err(|e| e.to_string())?;
    if !file.metadata().map_err(|e| e.to_string())?.is_file() {
        return Err("expected a regular file".into());
    }
    file.take(limit + 1)
        .read_to_end(&mut bytes)
        .map_err(|e| e.to_string())?;
    if bytes.len() as u64 > limit {
        return Err("oversized input".into());
    }
    serde_json::from_slice(&bytes).map_err(|e| e.to_string())
}

fn hex(b: &[u8]) -> String {
    use std::fmt::Write;
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        write!(s, "{x:02x}").expect("String write");
    }
    s
}

fn request(
    c: &Capture,
) -> Result<([u8; 32], WorkerQueryAuth, PackedStreamBatchQuery, Vec<u8>), String> {
    let qa = raw_hex(&c.qauth_wire_hex, 291)?;
    let q = raw_hex(&c.query_wire_hex, 1 << 20)?;
    let kb = raw_hex(&c.ksk_wire_hex, 1 << 20)?;
    let auth = WorkerQueryAuth::from_bytes(&qa).ok_or("invalid QAUTH")?;
    if !auth.verify() || qa != auth.to_bytes() {
        return Err("unsigned or noncanonical QAUTH".into());
    }
    let query = PackedStreamBatchQuery::from_bytes(&q).ok_or("invalid packed request")?;
    if query.to_bytes() != q {
        return Err("noncanonical packed request".into());
    }
    let mut identity = Sha256::new();
    identity.update(DOMAIN);
    for part in [&qa, &q, &kb] {
        identity.update(
            u32::try_from(part.len())
                .map_err(|_| "oversized request field")?
                .to_le_bytes(),
        );
        identity.update(part);
    }
    let h: [u8; 32] = identity.finalize().into();
    Ok((h, auth, query, kb))
}

fn verify(c: Capture, reply: Reply, p: Pins, gguf: &Path) -> Result<serde_json::Value, String> {
    let (request_hash, auth, query, kb) = request(&c)?;
    if request_hash != pin::<32>(&p.request_sha256)? {
        return Err("wrong authorized request".into());
    }
    if !matches!(p.security, 80)
        || !matches!(p.seq, 24 | 48)
        || u64::from(p.matrix_idx) + 1 != p.seq
        || p.model_id != 1
        || p.min_slot > p.observed_slot
        || p.observed_slot >= p.expiry_slot
        || auth.channel != pin::<32>(&p.channel)?
        || auth.client_pubkey.0 != pin::<57>(&p.client_ed448)?
        || auth.seq != p.seq
        || auth.min_slot != p.min_slot
        || auth.fee != 0
    {
        return Err("wrong buyer, channel, group or window".into());
    }
    let cfg = config();
    if p.crs_seed != hex(&cfg.crs_seed) {
        return Err("wrong CRS".into());
    }
    let params = SecurityTier::Everyday80.stream_profile().params();
    let ksk = KskUpload::from_bytes(&kb, &params).ok_or("invalid packed KSK")?;
    if ksk.to_bytes(&params) != kb
        || query.dispute58_query_root() != Some(auth.query_root)
        || ksk_upload_dispute58_root(std::slice::from_ref(&ksk)) != Some(auth.ksk_root)
        || query.packed_rows != 1
        || query.layer != u64::from(p.matrix_idx)
        || query.ring_n != params.n
    {
        return Err("input differs from signed R1 roots".into());
    }
    let response_bytes = raw_hex(&reply.response_wire_hex, 4 << 20)?;
    let response =
        PackedStreamResponse::from_bytes(&response_bytes).ok_or("invalid packed answer")?;
    if response.to_bytes() != response_bytes || response.packed_rows != 1 {
        return Err("noncanonical R1 answer".into());
    }
    let receipt_bytes = raw_hex(&reply.receipt_wire_hex, 8192)?;
    let receipt =
        WorkerStreamReceipt::from_bytes(&receipt_bytes).ok_or("invalid signed receipt")?;
    let expected = ReceiptExpectation {
        expected_worker_pk: pin::<57>(&p.worker_ed448)?,
        expected_model_id: p.model_id,
        expected_matrix_idx: p.matrix_idx,
        expected_m_rows: 1,
        non_zero_mldsa44_pin: pin::<32>(&p.mldsa44_pin)?,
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
    if receipt.issued_slot >= p.expiry_slot {
        return Err("receipt after deadline".into());
    }

    // This load pins the exact 429,183,456-byte production model and its SHA-256.
    let model = PaidModel::load(gguf)?.into_weights();
    let weights = model.worker_weights(false, false);
    let w = weights
        .get(p.matrix_idx as usize)
        .ok_or("matrix outside paid model")?;
    if w.k != query.k
        || w.n != response.n_cols
        || query.block_cols != default_packed_block_cols(params.n, w.k, 1).ok_or("packing width")?
    {
        return Err("wrong model geometry".into());
    }
    let iw = w.to_col_max_norm7_int_weight().map_err(|e| e.to_string())?;
    let offset = replay_packed_capture(
        &iw,
        &params,
        &cfg.crs_seed,
        1,
        query.block_cols,
        &query,
        &ksk,
        &response,
    )?
    .ok_or("signed answer fails independent model replay")?;
    if offset != 0 {
        return Err("nonzero R1 offset".into());
    }
    Ok(
        serde_json::json!({"valid":true,"request_sha256":hex(&request_hash),
        "response_sha256":hex(&Sha256::digest(&response_bytes)),
        "receipt_digest":hex(&checked.digest()),"seq":p.seq,"matrix":p.matrix_idx}),
    )
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    match args.as_slice() {
        [_, command] if command == "config" => {
            let cfg = config();
            println!(
                "{}",
                serde_json::json!({"crs_seed":hex(&cfg.crs_seed),
                "model_sha256":"36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa",
                "security":80,"profile":"Everyday80","model_id":1,
                "eligible_sequences":[24,48],"packed_rows":1})
            );
        }
        [_, command, capture] if command == "digest" => {
            let c: Capture = read(Path::new(capture), 16 << 20)?;
            let (digest, _, _, _) = request(&c)?;
            println!("{}", hex(&digest));
        }
        [_, command, capture, reply, pins, gguf] if command == "verify" => {
            let c: Capture = read(Path::new(capture), 16 << 20)?;
            let r: Reply = read(Path::new(reply), 16 << 20)?;
            let p: Pins = read(Path::new(pins), 1 << 20)?;
            println!("{}", verify(c, r, p, Path::new(gguf))?);
        }
        _ => return Err(
            "usage: conditional_replay config | digest REQUEST | verify REQUEST REPLY PINS GGUF"
                .into(),
        ),
    }
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("conditional replay refused: {e}");
        std::process::exit(1);
    }
}
