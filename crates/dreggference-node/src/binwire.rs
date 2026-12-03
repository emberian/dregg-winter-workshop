// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Flat little-endian multiplexed binary framing (`DRGBIN01`) for `dreggference-node`.
//!
//! Eliminates Base64/JSON serialization overhead across 256–401 layer calls per session and
//! powers:
//! - Exact 54-bit packed `KskUpload` pre-staging (`54.0 KiB` `Everyday80`, `108.0 KiB` `Standard128`),
//! - `b*`-only compact happy-path downlink (`OP_QUERY_COMPACT`: `0 B` of `Y_q5` and `0 B` of `Z_wrap`!),
//! - Zero-overhead `/evidence/row` challenge fallback (`OP_EVIDENCE_ROW`) if pre-decrypt check rejects,
//! - Works identically over raw persistent `TCP_NODELAY` `DRGBIN01` sockets AND HTTP/1.1 `Keep-Alive`
//!   `POST /bin` (`Content-Type: application/octet-stream`).

use std::io::{Read, Write};

use dark_pouw::stream_reinspire::KskUpload;
use dreggference_wire::channel::{ChannelState, Projection};

use crate::channel::{Acknowledgement, AttestedResponse, BatchAttest, CoSigned};
use crate::inference::{pack_u54, unpack_u54};
use crate::NodeError;

pub const DRGBIN_MAGIC: [u8; 8] = *b"DRGBIN01";
pub const FRAME_HEADER_LEN: usize = 16;
pub const MAX_FRAME_PAYLOAD: usize = 32 * 1024 * 1024;

pub const OP_INFO: u8 = 0;
pub const OP_STREAM_PARAMS: u8 = 1;
pub const OP_STAGE_KSK: u8 = 2;
pub const OP_QUERY_COMPACT: u8 = 3;
pub const OP_QUERY_FULL: u8 = 4;
pub const OP_ACK: u8 = 5;
pub const OP_EVIDENCE_ROW: u8 = 6;
pub const OP_SETTLE: u8 = 7;
/// Worker to client: a signed `BatchAttest` (two 32-byte roots, no rows).
pub const OP_BATCH_ATTEST: u8 = 8;
/// Client to worker: the beacon-selected steps of a committed batch to open.
pub const OP_AUDIT_OPEN: u8 = 9;
pub const OP_RESP_BIT: u8 = 0x80;
pub const OP_ERROR: u8 = 0xFF;

pub const FLAG_COMPACT_BSTAR_ONLY: u8 = 0x01;
pub const FLAG_MANIFEST_MATRIX: u8 = 0x02;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DrgBinFrame {
    pub stream_id: u32,
    pub op: u8,
    pub flags: u8,
    pub matrix_idx: u16,
    pub payload: Vec<u8>,
}

impl DrgBinFrame {
    pub fn response(stream_id: u32, req_op: u8, flags: u8, matrix_idx: u16, payload: Vec<u8>) -> Self {
        Self {
            stream_id,
            op: req_op | OP_RESP_BIT,
            flags,
            matrix_idx,
            payload,
        }
    }

    pub fn error(stream_id: u32, msg: impl AsRef<str>) -> Self {
        Self {
            stream_id,
            op: OP_ERROR,
            flags: 0,
            matrix_idx: 0,
            payload: msg.as_ref().as_bytes().to_vec(),
        }
    }

    pub fn write_to(&self, w: &mut impl Write) -> std::io::Result<usize> {
        let len = u32::try_from(self.payload.len()).map_err(|_| {
            std::io::Error::new(std::io::ErrorKind::InvalidInput, "DRGBIN01 payload too large")
        })?;
        let mut hdr = [0u8; FRAME_HEADER_LEN];
        hdr[0..4].copy_from_slice(&self.stream_id.to_le_bytes());
        hdr[4] = self.op;
        hdr[5] = self.flags;
        hdr[6..8].copy_from_slice(&self.matrix_idx.to_le_bytes());
        hdr[8..12].copy_from_slice(&len.to_le_bytes());
        // hdr[12..16] reserved = 0
        w.write_all(&hdr)?;
        if !self.payload.is_empty() {
            w.write_all(&self.payload)?;
        }
        w.flush()?;
        Ok(FRAME_HEADER_LEN + self.payload.len())
    }

    pub fn read_from(r: &mut impl Read) -> std::io::Result<Option<Self>> {
        let mut hdr = [0u8; FRAME_HEADER_LEN];
        let mut read_n = 0usize;
        while read_n < FRAME_HEADER_LEN {
            match r.read(&mut hdr[read_n..]) {
                Ok(0) if read_n == 0 => return Ok(None),
                Ok(0) => {
                    return Err(std::io::Error::new(
                        std::io::ErrorKind::UnexpectedEof,
                        "truncated DRGBIN01 header",
                    ));
                }
                Ok(n) => read_n += n,
                Err(ref e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
                Err(e) => return Err(e),
            }
        }
        let stream_id = u32::from_le_bytes(hdr[0..4].try_into().unwrap());
        let op = hdr[4];
        let flags = hdr[5];
        let matrix_idx = u16::from_le_bytes(hdr[6..8].try_into().unwrap());
        let payload_len = u32::from_le_bytes(hdr[8..12].try_into().unwrap()) as usize;
        if payload_len > MAX_FRAME_PAYLOAD {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("DRGBIN01 payload {payload_len} exceeds {MAX_FRAME_PAYLOAD}"),
            ));
        }
        let mut payload = vec![0u8; payload_len];
        if payload_len > 0 {
            r.read_exact(&mut payload)?;
        }
        Ok(Some(Self {
            stream_id,
            op,
            flags,
            matrix_idx,
            payload,
        }))
    }

    pub fn encode_http_body(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(8 + FRAME_HEADER_LEN + self.payload.len());
        out.extend_from_slice(&DRGBIN_MAGIC);
        let _ = self.write_to(&mut out);
        out
    }

    pub fn decode_http_body(body: &[u8]) -> Result<Self, NodeError> {
        if body.len() < 8 + FRAME_HEADER_LEN || body[..8] != DRGBIN_MAGIC {
            return Err(NodeError::Serialization("invalid DRGBIN01 HTTP body magic".into()));
        }
        let mut cursor = &body[8..];
        let frame = Self::read_from(&mut cursor)
            .map_err(|e| NodeError::Serialization(e.to_string()))?
            .ok_or_else(|| NodeError::Serialization("empty DRGBIN01 HTTP body".into()))?;
        if !cursor.is_empty() {
            return Err(NodeError::Serialization("trailing bytes in DRGBIN01 HTTP body".into()));
        }
        Ok(frame)
    }
}

// -----------------------------------------------------------------------------------------------
// Flat Little-Endian Payload Codecs (`0` Base64, exact 54-bit `Q_STREAM` packing)
// -----------------------------------------------------------------------------------------------

fn take<'a>(src: &mut &'a [u8], n: usize) -> Result<&'a [u8], NodeError> {
    if src.len() < n {
        return Err(NodeError::Serialization(format!(
            "DRGBIN01 payload underflow: need {n}, have {}",
            src.len()
        )));
    }
    let (head, tail) = src.split_at(n);
    *src = tail;
    Ok(head)
}

fn read_u8(s: &mut &[u8]) -> Result<u8, NodeError> {
    Ok(take(s, 1)?[0])
}
fn read_u16(s: &mut &[u8]) -> Result<u16, NodeError> {
    Ok(u16::from_le_bytes(take(s, 2)?.try_into().unwrap()))
}
fn read_u32(s: &mut &[u8]) -> Result<u32, NodeError> {
    Ok(u32::from_le_bytes(take(s, 4)?.try_into().unwrap()))
}
fn read_u64(s: &mut &[u8]) -> Result<u64, NodeError> {
    Ok(u64::from_le_bytes(take(s, 8)?.try_into().unwrap()))
}
fn read_i64(s: &mut &[u8]) -> Result<i64, NodeError> {
    Ok(i64::from_le_bytes(take(s, 8)?.try_into().unwrap()))
}
fn read_arr<const N: usize>(s: &mut &[u8]) -> Result<[u8; N], NodeError> {
    Ok(take(s, N)?.try_into().unwrap())
}

pub struct StageKskBin {
    pub session_id: String,
    pub uploads: Vec<KskUpload>,
}

impl StageKskBin {
    pub fn encode(session_id: &str, uploads: &[KskUpload]) -> Result<Vec<u8>, NodeError> {
        if uploads.is_empty() || uploads[0].b.is_empty() {
            return Err(NodeError::Serialization("empty KSK upload".into()));
        }
        let sid = session_id.as_bytes();
        let rows = u16::try_from(uploads.len())
            .map_err(|_| NodeError::Serialization("too many KSK rows".into()))?;
        let ell = u8::try_from(uploads[0].b.len())
            .map_err(|_| NodeError::Serialization("invalid ell".into()))?;
        let ring_n = uploads[0].b[0].len();
        let mut flat = Vec::with_capacity(uploads.len() * usize::from(ell) * ring_n);
        for u in uploads {
            if u.b.len() != usize::from(ell) || u.b.iter().any(|p| p.len() != ring_n) {
                return Err(NodeError::Serialization("irregular KSK polynomial shape".into()));
            }
            for poly in &u.b {
                flat.extend_from_slice(poly);
            }
        }
        let packed = pack_u54(&flat)?;
        let mut out = Vec::with_capacity(2 + sid.len() + 2 + 1 + 4 + packed.len());
        out.extend_from_slice(&(sid.len() as u16).to_le_bytes());
        out.extend_from_slice(sid);
        out.extend_from_slice(&rows.to_le_bytes());
        out.push(ell);
        out.extend_from_slice(&(ring_n as u32).to_le_bytes());
        out.extend_from_slice(&packed);
        Ok(out)
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let sid_len = usize::from(read_u16(&mut src)?);
        let sid = std::str::from_utf8(take(&mut src, sid_len)?)
            .map_err(|e| NodeError::Serialization(e.to_string()))?
            .to_string();
        let rows = usize::from(read_u16(&mut src)?);
        let ell = usize::from(read_u8(&mut src)?);
        let ring_n = read_u32(&mut src)? as usize;
        if rows == 0 || ell == 0 || ring_n == 0 {
            return Err(NodeError::Serialization("zero KSK dimension".into()));
        }
        let count = rows
            .checked_mul(ell)
            .and_then(|v| v.checked_mul(ring_n))
            .ok_or_else(|| NodeError::Serialization("KSK count overflow".into()))?;
        let flat = unpack_u54(src, count)?;
        let mut uploads = Vec::with_capacity(rows);
        let mut idx = 0usize;
        for _ in 0..rows {
            let mut b = Vec::with_capacity(ell);
            for _ in 0..ell {
                b.push(flat[idx..idx + ring_n].to_vec());
                idx += ring_n;
            }
            uploads.push(KskUpload { b });
        }
        Ok(Self {
            session_id: sid,
            uploads,
        })
    }
}

pub struct QueryBinReq {
    pub channel: [u8; 32],
    pub user: [u8; 32],
    pub deposit_cap: u64,
    pub seq: u64,
    pub fee: u64,
    pub m_rows: u32,
    pub session_id: Option<String>,
    pub b_i40: Vec<u8>,
}

impl QueryBinReq {
    pub fn encode(&self) -> Vec<u8> {
        let sid = self.session_id.as_deref().unwrap_or("").as_bytes();
        let mut out = Vec::with_capacity(32 + 32 + 8 * 3 + 4 + 2 + sid.len() + 4 + self.b_i40.len());
        out.extend_from_slice(&self.channel);
        out.extend_from_slice(&self.user);
        out.extend_from_slice(&self.deposit_cap.to_le_bytes());
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.fee.to_le_bytes());
        out.extend_from_slice(&self.m_rows.to_le_bytes());
        out.extend_from_slice(&(sid.len() as u16).to_le_bytes());
        out.extend_from_slice(sid);
        out.extend_from_slice(&(self.b_i40.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.b_i40);
        out
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let channel = read_arr::<32>(&mut src)?;
        let user = read_arr::<32>(&mut src)?;
        let deposit_cap = read_u64(&mut src)?;
        let seq = read_u64(&mut src)?;
        let fee = read_u64(&mut src)?;
        let m_rows = read_u32(&mut src)?;
        let sid_len = usize::from(read_u16(&mut src)?);
        let session_id = if sid_len == 0 {
            None
        } else {
            Some(
                std::str::from_utf8(take(&mut src, sid_len)?)
                    .map_err(|e| NodeError::Serialization(e.to_string()))?
                    .to_string(),
            )
        };
        let b_len = read_u32(&mut src)? as usize;
        let b_i40 = take(&mut src, b_len)?.to_vec();
        if !src.is_empty() {
            return Err(NodeError::Serialization("trailing bytes in QueryBinReq".into()));
        }
        Ok(Self {
            channel,
            user,
            deposit_cap,
            seq,
            fee,
            m_rows,
            session_id,
            b_i40,
        })
    }
}

/// **`b*`-Only Compact Query Response (`0 B` of `Y_q5`, `0 B` of `Z_wrap`, exact 54-bit `b*`!)**.
pub struct QueryCompactBinResp {
    pub attested: AttestedResponse,
    pub b_star: Vec<u64>,
}

impl QueryCompactBinResp {
    pub fn encode(attested: &AttestedResponse, b_star: &[u64]) -> Result<Vec<u8>, NodeError> {
        let packed = pack_u54(b_star)?;
        let mut out = Vec::with_capacity(196 + 4 + packed.len());
        write_attested_header(&mut out, attested);
        out.extend_from_slice(&(b_star.len() as u32).to_le_bytes());
        out.extend_from_slice(&packed);
        Ok(out)
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let attested = read_attested_header(&mut src)?;
        let count = read_u32(&mut src)? as usize;
        let b_star = unpack_u54(src, count)?;
        Ok(Self { attested, b_star })
    }
}

/// Full binary query response (`Y_q5` at 5 B/elem + `Z_wrap` at 8 B/elem + optional 54-bit `b*`).
pub struct QueryFullBinResp {
    pub attested: AttestedResponse,
    pub b_star: Option<Vec<u64>>,
}

impl QueryFullBinResp {
    pub fn encode(
        attested: &AttestedResponse,
        b_star: Option<&[u64]>,
    ) -> Result<Vec<u8>, NodeError> {
        let mut out = Vec::with_capacity(196 + 8 + attested.y_q5.len() * 13);
        write_attested_header(&mut out, attested);
        out.extend_from_slice(&(attested.y_q5.len() as u32).to_le_bytes());
        for &y in &attested.y_q5 {
            out.extend_from_slice(&y.to_le_bytes()[..5]);
        }
        out.extend_from_slice(&(attested.z_wrap.len() as u32).to_le_bytes());
        for &z in &attested.z_wrap {
            out.extend_from_slice(&z.to_le_bytes());
        }
        if let Some(bs) = b_star {
            out.push(1);
            out.extend_from_slice(&(bs.len() as u32).to_le_bytes());
            out.extend_from_slice(&pack_u54(bs)?);
        } else {
            out.push(0);
        }
        Ok(out)
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let mut attested = read_attested_header(&mut src)?;
        let y_len = read_u32(&mut src)? as usize;
        let y_bytes = take(&mut src, y_len * 5)?;
        let mut y_q5 = Vec::with_capacity(y_len);
        for chunk in y_bytes.chunks_exact(5) {
            let mut b = [0u8; 8];
            b[..5].copy_from_slice(chunk);
            y_q5.push(u64::from_le_bytes(b));
        }
        let z_len = read_u32(&mut src)? as usize;
        let mut z_wrap = Vec::with_capacity(z_len);
        for _ in 0..z_len {
            z_wrap.push(read_i64(&mut src)?);
        }
        attested.y_q5 = y_q5;
        attested.z_wrap = z_wrap;
        let b_star = match read_u8(&mut src)? {
            0 => {
                if !src.is_empty() {
                    return Err(NodeError::Serialization("trailing bytes in QueryFullBinResp".into()));
                }
                None
            }
            1 => {
                let count = read_u32(&mut src)? as usize;
                Some(unpack_u54(src, count)?)
            }
            _ => return Err(NodeError::Serialization("invalid b_star flag".into())),
        };
        Ok(Self { attested, b_star })
    }
}

fn write_attested_header(out: &mut Vec<u8>, a: &AttestedResponse) {
    out.extend_from_slice(&a.seq.to_le_bytes());
    out.extend_from_slice(&a.projection.model_id.to_le_bytes());
    out.extend_from_slice(&a.projection.m.to_le_bytes());
    out.extend_from_slice(&a.projection.n.to_le_bytes());
    out.extend_from_slice(&a.projection.prompt_root);
    out.extend_from_slice(&a.projection.response_root);
    out.extend_from_slice(&a.fee.to_le_bytes());
    out.extend_from_slice(&a.aux_tag);
    out.extend_from_slice(&a.attestation);
}

fn read_attested_header(src: &mut &[u8]) -> Result<AttestedResponse, NodeError> {
    let seq = read_u64(src)?;
    let model_id = read_u64(src)?;
    let m = read_u32(src)?;
    let n = read_u32(src)?;
    let prompt_root = read_arr::<32>(src)?;
    let response_root = read_arr::<32>(src)?;
    let fee = read_u64(src)?;
    let aux_tag = read_arr::<32>(src)?;
    let attestation = read_arr::<64>(src)?;
    Ok(AttestedResponse {
        seq,
        projection: Projection {
            model_id,
            m,
            n,
            prompt_root,
            response_root,
        },
        fee,
        aux_tag,
        y_q5: Vec::new(),
        z_wrap: Vec::new(),
        attestation,
    })
}

pub fn encode_ack_bin_req(channel: &[u8; 32], ack: &Acknowledgement) -> Vec<u8> {
    let mut out = Vec::with_capacity(32 + ChannelState::LEN + 64);
    out.extend_from_slice(channel);
    out.extend_from_slice(&ack.state.encode());
    out.extend_from_slice(&ack.user_signature);
    out
}

pub fn decode_ack_bin_req(mut src: &[u8]) -> Result<([u8; 32], Acknowledgement), NodeError> {
    let channel = read_arr::<32>(&mut src)?;
    let state = ChannelState::decode(take(&mut src, ChannelState::LEN)?)
        .ok_or_else(|| NodeError::Serialization("invalid ChannelState".into()))?;
    let user_signature = read_arr::<64>(&mut src)?;
    if !src.is_empty() {
        return Err(NodeError::Serialization("trailing bytes in AckBinReq".into()));
    }
    Ok((
        channel,
        Acknowledgement {
            state,
            user_signature,
        },
    ))
}

pub fn encode_cosigned_bin(cs: &CoSigned) -> Vec<u8> {
    let mut out = Vec::with_capacity(ChannelState::LEN + 128);
    out.extend_from_slice(&cs.state.encode());
    out.extend_from_slice(&cs.user_signature);
    out.extend_from_slice(&cs.worker_signature);
    out
}

pub fn decode_cosigned_bin(mut src: &[u8]) -> Result<CoSigned, NodeError> {
    let state = ChannelState::decode(take(&mut src, ChannelState::LEN)?)
        .ok_or_else(|| NodeError::Serialization("invalid ChannelState".into()))?;
    let user_signature = read_arr::<64>(&mut src)?;
    let worker_signature = read_arr::<64>(&mut src)?;
    if !src.is_empty() {
        return Err(NodeError::Serialization("trailing bytes in CoSigned".into()));
    }
    Ok(CoSigned {
        state,
        user_signature,
        worker_signature,
    })
}

pub fn encode_evidence_row_req(channel: &[u8; 32], seq: u64, row: u32) -> Vec<u8> {
    let mut out = Vec::with_capacity(44);
    out.extend_from_slice(channel);
    out.extend_from_slice(&seq.to_le_bytes());
    out.extend_from_slice(&row.to_le_bytes());
    out
}

pub fn decode_evidence_row_req(mut src: &[u8]) -> Result<([u8; 32], u64, u32), NodeError> {
    let channel = read_arr::<32>(&mut src)?;
    let seq = read_u64(&mut src)?;
    let row = read_u32(&mut src)?;
    if !src.is_empty() {
        return Err(NodeError::Serialization("trailing bytes in EvidenceRowReq".into()));
    }
    Ok((channel, seq, row))
}

pub struct EvidenceRowBinResp {
    pub seq: u64,
    pub n_cols: u32,
    pub y_q5: Vec<u64>,
    pub z_wrap: Vec<i64>,
}

impl EvidenceRowBinResp {
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 + self.y_q5.len() * 13);
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.n_cols.to_le_bytes());
        out.extend_from_slice(&(self.y_q5.len() as u32).to_le_bytes());
        for &y in &self.y_q5 {
            out.extend_from_slice(&y.to_le_bytes()[..5]);
        }
        for &z in &self.z_wrap {
            out.extend_from_slice(&z.to_le_bytes());
        }
        out
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let seq = read_u64(&mut src)?;
        let n_cols = read_u32(&mut src)?;
        let count = read_u32(&mut src)? as usize;
        let y_bytes = take(&mut src, count * 5)?;
        let mut y_q5 = Vec::with_capacity(count);
        for chunk in y_bytes.chunks_exact(5) {
            let mut b = [0u8; 8];
            b[..5].copy_from_slice(chunk);
            y_q5.push(u64::from_le_bytes(b));
        }
        let mut z_wrap = Vec::with_capacity(count);
        for _ in 0..count {
            z_wrap.push(read_i64(&mut src)?);
        }
        if !src.is_empty() {
            return Err(NodeError::Serialization("trailing bytes in EvidenceRowBinResp".into()));
        }
        Ok(Self {
            seq,
            n_cols,
            y_q5,
            z_wrap,
        })
    }
}

/// `channel (32) || batch_seq (8) || matrix_idx (4) || cohort_b_root (32) || cohort_y_root (32) ||
/// signature (64)`: `172 B` for a whole batch, independent of its row count.
pub const BATCH_ATTEST_BIN_LEN: usize = 32 + 8 + 4 + 32 + 32 + 64;

pub fn encode_batch_attest_bin(b: &BatchAttest) -> Vec<u8> {
    let mut out = Vec::with_capacity(BATCH_ATTEST_BIN_LEN);
    out.extend_from_slice(&b.channel);
    out.extend_from_slice(&b.batch_seq.to_le_bytes());
    out.extend_from_slice(&b.matrix_idx.to_le_bytes());
    out.extend_from_slice(&b.cohort_b_root);
    out.extend_from_slice(&b.cohort_y_root);
    out.extend_from_slice(&b.signature);
    out
}

pub fn decode_batch_attest_bin(mut src: &[u8]) -> Result<BatchAttest, NodeError> {
    let channel = read_arr::<32>(&mut src)?;
    let batch_seq = read_u64(&mut src)?;
    let matrix_idx = read_u32(&mut src)?;
    let cohort_b_root = read_arr::<32>(&mut src)?;
    let cohort_y_root = read_arr::<32>(&mut src)?;
    let signature = read_arr::<64>(&mut src)?;
    if !src.is_empty() {
        return Err(NodeError::Serialization("trailing bytes in BatchAttest".into()));
    }
    Ok(BatchAttest { channel, batch_seq, matrix_idx, cohort_b_root, cohort_y_root, signature })
}

/// The most rows one audit request may name.
pub const MAX_AUDIT_ROWS: usize = 1 << 16;

/// `channel (32) || batch_seq (8) || count (4) || rows (4 each)`.
pub fn encode_audit_open_req(channel: &[u8; 32], batch_seq: u64, rows: &[u32]) -> Vec<u8> {
    let mut out = Vec::with_capacity(44 + 4 * rows.len());
    out.extend_from_slice(channel);
    out.extend_from_slice(&batch_seq.to_le_bytes());
    out.extend_from_slice(&(rows.len() as u32).to_le_bytes());
    for r in rows {
        out.extend_from_slice(&r.to_le_bytes());
    }
    out
}

pub fn decode_audit_open_req(mut src: &[u8]) -> Result<([u8; 32], u64, Vec<u32>), NodeError> {
    let channel = read_arr::<32>(&mut src)?;
    let batch_seq = read_u64(&mut src)?;
    let count = read_u32(&mut src)? as usize;
    if count > MAX_AUDIT_ROWS {
        return Err(NodeError::Serialization("too many audit rows".into()));
    }
    let mut rows = Vec::with_capacity(count);
    for _ in 0..count {
        rows.push(read_u32(&mut src)?);
    }
    if !src.is_empty() {
        return Err(NodeError::Serialization("trailing bytes in AuditOpenReq".into()));
    }
    Ok((channel, batch_seq, rows))
}

#[cfg(test)]
mod audit_codec_tests {
    use super::*;

    #[test]
    fn batch_attest_and_audit_open_roundtrip() {
        let b = BatchAttest {
            channel: [1; 32],
            batch_seq: 9,
            matrix_idx: 3,
            cohort_b_root: [2; 32],
            cohort_y_root: [3; 32],
            signature: [4; 64],
        };
        let wire = encode_batch_attest_bin(&b);
        assert_eq!(wire.len(), BATCH_ATTEST_BIN_LEN);
        assert_eq!(decode_batch_attest_bin(&wire).unwrap(), b);
        assert!(decode_batch_attest_bin(&wire[1..]).is_err());
        let req = encode_audit_open_req(&[5; 32], 9, &[0, 17, 4095]);
        assert_eq!(decode_audit_open_req(&req).unwrap(), ([5; 32], 9, vec![0, 17, 4095]));
        let mut over = req.clone();
        over[40..44].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(decode_audit_open_req(&over).is_err());
    }
}
