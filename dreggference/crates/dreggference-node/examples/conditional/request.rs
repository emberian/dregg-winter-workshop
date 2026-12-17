//! Canonical query identity shared by the pre-dispatch host and arithmetic checker.
use dark_pouw::stream_reinspire::{ksk_upload_dispute58_root, KskUpload, PackedStreamBatchQuery};
use dreggference_node::{inference::SecurityTier, worker_ed448::WorkerQueryAuth};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::{fs::File, io::Read, path::Path};

const DOMAIN: &[u8] = b"DWW/R1/REQUEST/v1";

#[derive(Deserialize)]
pub(super) struct Capture {
    qauth_wire_hex: String,
    query_wire_hex: String,
    ksk_wire_hex: String,
}

pub(super) fn raw_hex(s: &str, maximum: usize) -> Result<Vec<u8>, String> {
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

pub(super) fn pin<const N: usize>(s: &str) -> Result<[u8; N], String> {
    raw_hex(s, N)?
        .try_into()
        .map_err(|_| format!("expected {N}-byte pin"))
}

pub(super) fn read<T: serde::de::DeserializeOwned>(path: &Path, limit: u64) -> Result<T, String> {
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

pub(super) fn hex(b: &[u8]) -> String {
    use std::fmt::Write;
    let mut s = String::with_capacity(b.len() * 2);
    for x in b {
        write!(s, "{x:02x}").expect("String write");
    }
    s
}

pub(super) fn request(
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

pub(super) fn signed_inputs(
    auth: &WorkerQueryAuth,
    query: &PackedStreamBatchQuery,
    kb: &[u8],
    matrix_idx: u32,
) -> Result<KskUpload, String> {
    let params = SecurityTier::Everyday80.stream_profile().params();
    let ksk = KskUpload::from_bytes(kb, &params).ok_or("invalid packed KSK")?;
    if ksk.to_bytes(&params) != kb
        || query.dispute58_query_root() != Some(auth.query_root)
        || ksk_upload_dispute58_root(std::slice::from_ref(&ksk)) != Some(auth.ksk_root)
        || query.packed_rows != 1
        || query.layer != u64::from(matrix_idx)
        || query.ring_n != params.n
    {
        return Err("input differs from signed R1 roots".into());
    }

    Ok(ksk)
}
