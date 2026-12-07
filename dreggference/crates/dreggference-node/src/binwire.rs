// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Flat little-endian multiplexed binary framing (`DRGBIN01`) for `dreggference-node`.
//!
//! Eliminates Base64/JSON serialization overhead across 256–401 layer calls per session and
//! powers:
//! - Exact `STREAM_Q_BITS` (58-bit) packed `KskUpload` pre-staging (`58.0 KiB` `Everyday80`, `116.0 KiB` `Standard128`),
//! - `b*` + `y_root` stream downlink (`OP_QUERY_COMPACT`: `0 B` of `Y`),
//! - `/evidence/row` for `PTJ1` (`Y_q5`) challenges (`OP_EVIDENCE_ROW`),
//! - Works identically over raw persistent `TCP_NODELAY` `DRGBIN01` sockets AND HTTP/1.1 `Keep-Alive`
//!   `POST /bin` (`Content-Type: application/octet-stream`).

use std::io::{Read, Write};

use dark_pouw::stream_reinspire::{
    pack_bits, unpack_bits, KskUpload, PackedStreamBatchQuery, PackedStreamResponse,
    StreamResponse, Q_STREAM, STREAM_Q_BITS,
};
use dregg_id::ed448::SIGNATURE_LEN as ED448_SIGNATURE_LEN;
use dreggference_wire::channel::{ChannelState, Projection};
use dreggference_wire::tab_voucher::{TabTickFrame, TAB_TICK_WIRE_BYTES};

use crate::channel::{Acknowledgement, AttestedResponse, BatchAttest, CoSigned};
use crate::worker_ed448::{
    WorkerQueryAuth, WorkerStreamReceipt, WORKER_QAUTH_WIRE_BYTES, WORKER_STREAM_RECEIPT_WIRE_BYTES,
};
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
/// Client to worker: pre-stage one shared `KskUpload` for multi-row packed `PackedStreamServerLayer`.
pub const OP_STAGE_PACKED_KSK: u8 = 10;
/// Client to worker: execute a multi-row `PackedStreamBatchQuery`, returning `b*`-only
/// `PackedStreamResponse` + `WorkerEd448Signer` receipt + per-row `Dispute58` `DRGD58OP1` open sigs.
pub const OP_QUERY_PACKED_COMPACT: u8 = 11;
/// Client to worker: stream one `108 B` post-quantum `TabTickFrame` (`DTIK0001`), verified in
/// `~114 ns` by `TabTickVerifier` on the server (`0` per-layer EC signatures).
pub const OP_PAY_TAB_TICK: u8 = 12;
pub const OP_RESP_BIT: u8 = 0x80;
pub const OP_ERROR: u8 = 0xFF;

pub const FLAG_COMPACT_BSTAR_ONLY: u8 = 0x01;
pub const FLAG_MANIFEST_MATRIX: u8 = 0x02;
pub const FLAG_PACKED_MULTI_ROW: u8 = 0x04;
pub const FLAG_HAS_ED448_RECEIPT: u8 = 0x08;
pub const FLAG_HAS_D58_OPEN_SIGS: u8 = 0x10;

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
// Flat Little-Endian Payload Codecs (`0` Base64, exact `STREAM_Q_BITS` `Q_STREAM` packing)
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
/// `count` canonical residues mod `Q_STREAM` from their exact `STREAM_Q_BITS` packing.
fn unpack_q(src: &[u8], count: usize) -> Result<Vec<u64>, NodeError> {
    unpack_bits(src, STREAM_Q_BITS, count)
        .filter(|v| v.iter().all(|&x| x < Q_STREAM))
        .ok_or_else(|| NodeError::Serialization("non-canonical Q_STREAM residues".into()))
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
        let packed = pack_bits(&flat, STREAM_Q_BITS);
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
        let flat = unpack_q(src, count)?;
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
    /// With a `session_id`: the `STREAM_Q_BITS`-packed stream query. Without: `PTJ1` signed-`i40` rows.
    pub query: Vec<u8>,
}

impl QueryBinReq {
    pub fn encode(&self) -> Vec<u8> {
        let sid = self.session_id.as_deref().unwrap_or("").as_bytes();
        let mut out = Vec::with_capacity(32 + 32 + 8 * 3 + 4 + 2 + sid.len() + 4 + self.query.len());
        out.extend_from_slice(&self.channel);
        out.extend_from_slice(&self.user);
        out.extend_from_slice(&self.deposit_cap.to_le_bytes());
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.fee.to_le_bytes());
        out.extend_from_slice(&self.m_rows.to_le_bytes());
        out.extend_from_slice(&(sid.len() as u16).to_le_bytes());
        out.extend_from_slice(sid);
        out.extend_from_slice(&(self.query.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.query);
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
        let query = take(&mut src, b_len)?.to_vec();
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
            query,
        })
    }
}

/// **Stream query response**: the attested receipt, then `b*` at `STREAM_Q_BITS` bits per coefficient and the
/// `32`-byte `y_root` (`0 B` of `Y`).
pub struct QueryCompactBinResp {
    pub attested: AttestedResponse,
    pub resp: StreamResponse,
}

impl QueryCompactBinResp {
    pub fn encode(attested: &AttestedResponse, resp: &StreamResponse) -> Vec<u8> {
        let mut out = Vec::with_capacity(196 + resp.wire_bytes());
        write_attested_header(&mut out, attested);
        out.extend_from_slice(&resp.to_bytes());
        out
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let attested = read_attested_header(&mut src)?;
        let resp = StreamResponse::from_bytes(src)
            .ok_or_else(|| NodeError::Serialization("malformed StreamResponse".into()))?;
        Ok(Self { attested, resp })
    }
}

/// Full binary `PTJ1` query response (`Y_q5` at 5 B/elem + `Z_wrap` at 8 B/elem).
pub struct QueryFullBinResp {
    pub attested: AttestedResponse,
}

impl QueryFullBinResp {
    pub fn encode(attested: &AttestedResponse) -> Vec<u8> {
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
        out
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
        if !src.is_empty() {
            return Err(NodeError::Serialization("trailing bytes in QueryFullBinResp".into()));
        }
        attested.y_q5 = y_q5;
        attested.z_wrap = z_wrap;
        Ok(Self { attested })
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

// -----------------------------------------------------------------------------------------------
// Packed Multi-Row `StreamReinsPIRe` & PQ `TabTickFrame` (`DTIK0001`) Binary Codecs
// -----------------------------------------------------------------------------------------------

/// `OP_STAGE_PACKED_KSK` request payload: stages ONE shared `KskUpload` covering `packed_rows`
/// activation rows packed into disjoint negacyclic ring slots (`block_cols == 0` lets the server
/// derive `default_packed_block_cols(ring_n, k, packed_rows)` per matrix).
#[derive(Clone, PartialEq, Eq)]
pub struct StagePackedKskBin {
    pub session_id: String,
    pub packed_rows: u32,
    pub block_cols: u32,
    pub upload: KskUpload,
}

impl StagePackedKskBin {
    pub fn encode(
        session_id: &str,
        packed_rows: u32,
        block_cols: u32,
        upload: &KskUpload,
    ) -> Result<Vec<u8>, NodeError> {
        if packed_rows == 0 || upload.b.is_empty() || upload.b[0].is_empty() {
            return Err(NodeError::Serialization("empty packed KSK upload".into()));
        }
        let sid = session_id.as_bytes();
        let sid_len = u16::try_from(sid.len())
            .map_err(|_| NodeError::Serialization("packed session_id too long".into()))?;
        let ell = u8::try_from(upload.b.len())
            .map_err(|_| NodeError::Serialization("invalid packed KSK ell".into()))?;
        let ring_n = upload.b[0].len();
        if !ring_n.is_power_of_two() || ring_n < 4 {
            return Err(NodeError::Serialization("invalid packed KSK ring_n".into()));
        }
        let mut flat = Vec::with_capacity(usize::from(ell) * ring_n);
        for poly in &upload.b {
            if poly.len() != ring_n || poly.iter().any(|&v| v >= Q_STREAM) {
                return Err(NodeError::Serialization(
                    "irregular or non-canonical packed KSK polynomial".into(),
                ));
            }
            flat.extend_from_slice(poly);
        }
        let packed = pack_bits(&flat, STREAM_Q_BITS);
        let mut out = Vec::with_capacity(2 + sid.len() + 4 + 4 + 1 + 4 + packed.len());
        out.extend_from_slice(&sid_len.to_le_bytes());
        out.extend_from_slice(sid);
        out.extend_from_slice(&packed_rows.to_le_bytes());
        out.extend_from_slice(&block_cols.to_le_bytes());
        out.push(ell);
        out.extend_from_slice(&(ring_n as u32).to_le_bytes());
        out.extend_from_slice(&packed);
        Ok(out)
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let sid_len = usize::from(read_u16(&mut src)?);
        let session_id = std::str::from_utf8(take(&mut src, sid_len)?)
            .map_err(|e| NodeError::Serialization(e.to_string()))?
            .to_string();
        let packed_rows = read_u32(&mut src)?;
        let block_cols = read_u32(&mut src)?;
        let ell = usize::from(read_u8(&mut src)?);
        let ring_n = read_u32(&mut src)? as usize;
        if packed_rows == 0 || ell == 0 || !ring_n.is_power_of_two() || ring_n < 4 {
            return Err(NodeError::Serialization("invalid packed KSK geometry".into()));
        }
        if block_cols > 0
            && (packed_rows as usize)
                .checked_mul(block_cols as usize)
                .is_none_or(|v| v > ring_n)
        {
            return Err(NodeError::Serialization(
                "packed_rows * block_cols exceeds ring_n".into(),
            ));
        }
        let count = ell
            .checked_mul(ring_n)
            .ok_or_else(|| NodeError::Serialization("packed KSK count overflow".into()))?;
        let flat = unpack_q(src, count)?;
        let b = flat.chunks_exact(ring_n).map(|c| c.to_vec()).collect();
        Ok(Self {
            session_id,
            packed_rows,
            block_cols,
            upload: KskUpload { b },
        })
    }
}

/// `OP_QUERY_PACKED_COMPACT` request payload: executes a multi-row [`PackedStreamBatchQuery`]
/// against a prestaged single-KSK session (`OP_STAGE_PACKED_KSK`), binding optional Ed448
/// `WorkerQueryAuth` and `court_id` for standalone `Dispute58` (`DRGD58OP1`) receipts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryPackedCompactBinReq {
    pub channel: [u8; 32],
    pub user: [u8; 32],
    pub deposit_cap: u64,
    pub seq: u64,
    pub fee: u64,
    pub court_id: [u8; 32],
    pub min_slot: u64,
    pub session_id: String,
    pub qauth: Option<WorkerQueryAuth>,
    pub query: PackedStreamBatchQuery,
}

impl QueryPackedCompactBinReq {
    pub fn encode(&self) -> Result<Vec<u8>, NodeError> {
        let sid = self.session_id.as_bytes();
        let sid_len = u16::try_from(sid.len())
            .map_err(|_| NodeError::Serialization("packed query session_id too long".into()))?;
        let q_bytes = self.query.to_bytes();
        let q_len = u32::try_from(q_bytes.len())
            .map_err(|_| NodeError::Serialization("packed query payload too large".into()))?;
        let auth_bytes = if self.qauth.is_some() {
            WORKER_QAUTH_WIRE_BYTES
        } else {
            0
        };
        let mut out = Vec::with_capacity(
            32 + 32 + 8 * 3 + 32 + 8 + 2 + sid.len() + 1 + auth_bytes + 4 + q_bytes.len(),
        );
        out.extend_from_slice(&self.channel);
        out.extend_from_slice(&self.user);
        out.extend_from_slice(&self.deposit_cap.to_le_bytes());
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.fee.to_le_bytes());
        out.extend_from_slice(&self.court_id);
        out.extend_from_slice(&self.min_slot.to_le_bytes());
        out.extend_from_slice(&sid_len.to_le_bytes());
        out.extend_from_slice(sid);
        match &self.qauth {
            Some(auth) => {
                out.push(1);
                out.extend_from_slice(&auth.to_bytes());
            }
            None => out.push(0),
        }
        out.extend_from_slice(&q_len.to_le_bytes());
        out.extend_from_slice(&q_bytes);
        Ok(out)
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let channel = read_arr::<32>(&mut src)?;
        let user = read_arr::<32>(&mut src)?;
        let deposit_cap = read_u64(&mut src)?;
        let seq = read_u64(&mut src)?;
        let fee = read_u64(&mut src)?;
        let court_id = read_arr::<32>(&mut src)?;
        let min_slot = read_u64(&mut src)?;
        let sid_len = usize::from(read_u16(&mut src)?);
        let session_id = std::str::from_utf8(take(&mut src, sid_len)?)
            .map_err(|e| NodeError::Serialization(e.to_string()))?
            .to_string();
        let has_qauth = read_u8(&mut src)?;
        let qauth = match has_qauth {
            0 => None,
            1 => {
                let raw = take(&mut src, WORKER_QAUTH_WIRE_BYTES)?;
                Some(
                    WorkerQueryAuth::from_bytes(raw)
                        .ok_or_else(|| NodeError::Serialization("malformed WorkerQueryAuth".into()))?,
                )
            }
            _ => {
                return Err(NodeError::Serialization(
                    "invalid has_qauth flag in QueryPackedCompactBinReq".into(),
                ));
            }
        };
        let q_len = read_u32(&mut src)? as usize;
        let q_bytes = take(&mut src, q_len)?;
        if !src.is_empty() {
            return Err(NodeError::Serialization(
                "trailing bytes in QueryPackedCompactBinReq".into(),
            ));
        }
        let query = PackedStreamBatchQuery::from_bytes(q_bytes)
            .ok_or_else(|| NodeError::Serialization("malformed PackedStreamBatchQuery".into()))?;
        Ok(Self {
            channel,
            user,
            deposit_cap,
            seq,
            fee,
            court_id,
            min_slot,
            session_id,
            qauth,
            query,
        })
    }
}

/// Worker-signed off-chain Ed448 receipt + crash-persistent anti-equivocation commitment
/// (`WorkerEd448Signer::sign_receipt_and_commitment`) attached to a packed query reply.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedEd448ReceiptBundle {
    pub receipt: WorkerStreamReceipt,
    pub commitment_sig: [u8; ED448_SIGNATURE_LEN],
    pub epoch: u64,
    pub pq_root: [u8; 32],
}

/// `OP_QUERY_PACKED_COMPACT` response payload: `b*`-only [`PackedStreamResponse`] + optional
/// `WorkerEd448Signer` receipt bundle + per-row `Dispute58` `y_root`s & `DRGD58OP1` Ed25519 sigs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryPackedCompactBinResp {
    pub resp: PackedStreamResponse,
    pub ed448_bundle: Option<PackedEd448ReceiptBundle>,
    pub per_row_y_roots: Vec<[u8; 32]>,
    pub per_row_d58_open_sigs: Vec<[u8; 64]>,
}

impl QueryPackedCompactBinResp {
    pub fn encode(&self) -> Result<Vec<u8>, NodeError> {
        if self.per_row_y_roots.len() != self.per_row_d58_open_sigs.len() {
            return Err(NodeError::Serialization(
                "per_row_y_roots and per_row_d58_open_sigs length mismatch".into(),
            ));
        }
        if !self.per_row_y_roots.is_empty() && self.per_row_y_roots.len() != self.resp.packed_rows {
            return Err(NodeError::Serialization(
                "per-row Dispute58 count must be 0 or packed_rows".into(),
            ));
        }
        let resp_bytes = self.resp.to_bytes();
        let resp_len = u32::try_from(resp_bytes.len())
            .map_err(|_| NodeError::Serialization("PackedStreamResponse too large".into()))?;
        let d58_rows = u16::try_from(self.per_row_y_roots.len())
            .map_err(|_| NodeError::Serialization("too many packed Dispute58 rows".into()))?;
        let ed_len = if self.ed448_bundle.is_some() {
            WORKER_STREAM_RECEIPT_WIRE_BYTES + ED448_SIGNATURE_LEN + 8 + 32
        } else {
            0
        };
        let mut out = Vec::with_capacity(
            4 + resp_bytes.len() + 1 + ed_len + 2 + self.per_row_y_roots.len() * (32 + 64),
        );
        out.extend_from_slice(&resp_len.to_le_bytes());
        out.extend_from_slice(&resp_bytes);
        match &self.ed448_bundle {
            Some(b) => {
                out.push(1);
                out.extend_from_slice(&b.receipt.to_bytes());
                out.extend_from_slice(&b.commitment_sig);
                out.extend_from_slice(&b.epoch.to_le_bytes());
                out.extend_from_slice(&b.pq_root);
            }
            None => out.push(0),
        }
        out.extend_from_slice(&d58_rows.to_le_bytes());
        for y_root in &self.per_row_y_roots {
            out.extend_from_slice(y_root);
        }
        for sig in &self.per_row_d58_open_sigs {
            out.extend_from_slice(sig);
        }
        Ok(out)
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let resp_len = read_u32(&mut src)? as usize;
        let resp_bytes = take(&mut src, resp_len)?;
        let resp = PackedStreamResponse::from_bytes(resp_bytes)
            .ok_or_else(|| NodeError::Serialization("malformed PackedStreamResponse".into()))?;
        let has_ed448 = read_u8(&mut src)?;
        let ed448_bundle = match has_ed448 {
            0 => None,
            1 => {
                let raw_rc = take(&mut src, WORKER_STREAM_RECEIPT_WIRE_BYTES)?;
                let receipt = WorkerStreamReceipt::from_bytes(raw_rc).ok_or_else(|| {
                    NodeError::Serialization("malformed WorkerStreamReceipt".into())
                })?;
                let commitment_sig = read_arr::<ED448_SIGNATURE_LEN>(&mut src)?;
                let epoch = read_u64(&mut src)?;
                let pq_root = read_arr::<32>(&mut src)?;
                Some(PackedEd448ReceiptBundle {
                    receipt,
                    commitment_sig,
                    epoch,
                    pq_root,
                })
            }
            _ => {
                return Err(NodeError::Serialization(
                    "invalid has_ed448 flag in QueryPackedCompactBinResp".into(),
                ));
            }
        };
        let d58_rows = usize::from(read_u16(&mut src)?);
        if d58_rows != 0 && d58_rows != resp.packed_rows {
            return Err(NodeError::Serialization(
                "d58_rows must be 0 or packed_rows".into(),
            ));
        }
        let mut per_row_y_roots = Vec::with_capacity(d58_rows);
        for _ in 0..d58_rows {
            per_row_y_roots.push(read_arr::<32>(&mut src)?);
        }
        let mut per_row_d58_open_sigs = Vec::with_capacity(d58_rows);
        for _ in 0..d58_rows {
            per_row_d58_open_sigs.push(read_arr::<64>(&mut src)?);
        }
        if !src.is_empty() {
            return Err(NodeError::Serialization(
                "trailing bytes in QueryPackedCompactBinResp".into(),
            ));
        }
        Ok(Self {
            resp,
            ed448_bundle,
            per_row_y_roots,
            per_row_d58_open_sigs,
        })
    }
}

/// Encode a canonical `108 B` [`TabTickFrame`] (`DTIK0001`) for `OP_PAY_TAB_TICK`.
#[inline]
pub fn encode_pay_tab_tick_req(frame: &TabTickFrame) -> [u8; TAB_TICK_WIRE_BYTES] {
    frame.to_wire_bytes()
}

/// Strictly decode a canonical `108 B` [`TabTickFrame`] (`DTIK0001`) for `OP_PAY_TAB_TICK`.
#[inline]
pub fn decode_pay_tab_tick_req(src: &[u8]) -> Result<TabTickFrame, NodeError> {
    TabTickFrame::from_wire_bytes(src)
        .map_err(|e| NodeError::Serialization(format!("malformed TabTickFrame: {e}")))
}

/// `OP_PAY_TAB_TICK` response payload (`16 B` flat LE): server acknowledgement after `~114 ns`
/// `TabTickVerifier::verify_wire_tick`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PayTabTickBinResp {
    pub delta_ticks: u32,
    pub highest_tick: u32,
    pub accrued_payout: u64,
}

impl PayTabTickBinResp {
    pub const LEN: usize = 16;

    pub fn encode(&self) -> [u8; Self::LEN] {
        let mut out = [0u8; Self::LEN];
        out[0..4].copy_from_slice(&self.delta_ticks.to_le_bytes());
        out[4..8].copy_from_slice(&self.highest_tick.to_le_bytes());
        out[8..16].copy_from_slice(&self.accrued_payout.to_le_bytes());
        out
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let delta_ticks = read_u32(&mut src)?;
        let highest_tick = read_u32(&mut src)?;
        let accrued_payout = read_u64(&mut src)?;
        if !src.is_empty() {
            return Err(NodeError::Serialization(
                "trailing bytes in PayTabTickBinResp".into(),
            ));
        }
        Ok(Self {
            delta_ticks,
            highest_tick,
            accrued_payout,
        })
    }
}

#[cfg(test)]
mod packed_and_tab_codec_tests {
    use super::*;
    use dregg_id::ed448::{Ed448Signature, Ed448SigningKey};

    #[test]
    fn packed_ksk_query_resp_and_tab_tick_wire_roundtrip() {
        let upload = KskUpload {
            b: vec![vec![1, 2, 3, 4], vec![5, 6, 7, Q_STREAM - 1]],
        };
        let enc_ksk = StagePackedKskBin::encode("sess-packed-1", 4, 1, &upload).unwrap();
        let dec_ksk = StagePackedKskBin::decode(&enc_ksk).unwrap();
        assert_eq!(dec_ksk.session_id, "sess-packed-1");
        assert_eq!(dec_ksk.packed_rows, 4);
        assert_eq!(dec_ksk.block_cols, 1);
        assert_eq!(dec_ksk.upload.b, upload.b);
        // Reject trailing bytes and invalid geometry
        let mut bad_ksk = enc_ksk.clone();
        bad_ksk.push(0);
        assert!(StagePackedKskBin::decode(&bad_ksk).is_err());

        let client_sk = Ed448SigningKey::from_seed([0x21; 57]);
        let worker_sk = Ed448SigningKey::from_seed([0x32; 57]);
        let qauth = WorkerQueryAuth::sign([0xAA; 32], 7, [0x11; 32], [0x22; 32], 100, 50, &client_sk);
        let query = PackedStreamBatchQuery {
            layer: 3,
            packed_rows: 4,
            k: 8,
            block_cols: 4,
            ring_n: 16,
            k_tiles: 2,
            b_packed: (0..32i64).map(|i| i - 16).collect(),
        };
        let req = QueryPackedCompactBinReq {
            channel: [0xAA; 32],
            user: [0xBB; 32],
            deposit_cap: 100_000,
            seq: 7,
            fee: 50,
            court_id: [0xCC; 32],
            min_slot: 100,
            session_id: "sess-packed-1".into(),
            qauth: Some(qauth),
            query: query.clone(),
        };
        let enc_req = req.encode().unwrap();
        let dec_req = QueryPackedCompactBinReq::decode(&enc_req).unwrap();
        assert_eq!(dec_req, req);
        let mut bad_req = enc_req.clone();
        bad_req.push(0x99);
        assert!(QueryPackedCompactBinReq::decode(&bad_req).is_err());

        let rc = WorkerStreamReceipt {
            channel: [0xAA; 32],
            worker: worker_sk.verifying_key(),
            model_id: 9,
            matrix_idx: 3,
            m_rows: 4,
            seq: 7,
            issued_slot: 101,
            query_root: [0x11; 32],
            ksk_root: [0x22; 32],
            y_root: [0x33; 32],
            b_star_root: [0x44; 32],
            fee: 50,
            signature: Ed448Signature([0u8; ED448_SIGNATURE_LEN]),
        }
        .sign(&worker_sk);
        let resp = QueryPackedCompactBinResp {
            resp: PackedStreamResponse {
                packed_rows: 4,
                n_cols: 4,
                b_star: (0..16u64).map(|i| i * 17).collect(),
                y_root: [0x33; 32],
            },
            ed448_bundle: Some(PackedEd448ReceiptBundle {
                receipt: rc,
                commitment_sig: [0x77; ED448_SIGNATURE_LEN],
                epoch: 5,
                pq_root: [0x88; 32],
            }),
            per_row_y_roots: vec![[0x51; 32], [0x52; 32], [0x53; 32], [0x54; 32]],
            per_row_d58_open_sigs: vec![[0x61; 64], [0x62; 64], [0x63; 64], [0x64; 64]],
        };
        let enc_resp = resp.encode().unwrap();
        let dec_resp = QueryPackedCompactBinResp::decode(&enc_resp).unwrap();
        assert_eq!(dec_resp, resp);
        let mut bad_resp = enc_resp.clone();
        bad_resp.push(1);
        assert!(QueryPackedCompactBinResp::decode(&bad_resp).is_err());

        let tick = TabTickFrame {
            tab_id: [0xA1; 32],
            allowance_id: [0xB2; 32],
            tick: 12,
            preimage: [0xC3; 32],
        };
        let enc_tick = encode_pay_tab_tick_req(&tick);
        assert_eq!(enc_tick.len(), TAB_TICK_WIRE_BYTES);
        assert_eq!(decode_pay_tab_tick_req(&enc_tick).unwrap(), tick);
        assert!(decode_pay_tab_tick_req(&enc_tick[..107]).is_err());

        let ack = PayTabTickBinResp {
            delta_ticks: 1,
            highest_tick: 12,
            accrued_payout: 12_000,
        };
        let enc_ack = ack.encode();
        assert_eq!(PayTabTickBinResp::decode(&enc_ack).unwrap(), ack);
        assert!(PayTabTickBinResp::decode(&enc_ack[..15]).is_err());
    }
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
