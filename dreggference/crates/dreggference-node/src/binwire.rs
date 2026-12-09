// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Flat little-endian multiplexed binary framing (`DRGBIN01`) for `dreggference-node`.
//!
//! Eliminates Base64/JSON serialization overhead across 256–401 layer calls per session and
//! powers:
//! - Exact `STREAM_Q_BITS` (58-bit) packed `KskUpload` pre-staging (`58.0 KiB` `Everyday80`, `116.0 KiB` `Standard128`),
//! - `b*` + `y_root` stream downlink (`OP_QUERY_COMPACT`: `0 B` of `Y`),
//! - multi-row packed `StreamReinsPIRe` with `Ed448` receipts and `Dispute58` open signatures
//!   (`OP_QUERY_PACKED_COMPACT`), and `108 B` post-quantum `PayWord` ticks (`OP_PAY_TAB_TICK`),
//! - Works identically over raw persistent `TCP_NODELAY` `DRGBIN01` sockets AND HTTP/1.1 `Keep-Alive`
//!   `POST /bin` (`Content-Type: application/octet-stream`).

use std::io::{Read, Write};

use dark_pouw::stream_reinspire::{
    ksk_upload_dispute58_root, pack_bits, unpack_bits, KskUpload, PackedStreamBatchQuery, PackedStreamResponse,
    StreamResponse, Q_STREAM, STREAM_Q_BITS,
};
use dregg_id::ed448::SIGNATURE_LEN as ED448_SIGNATURE_LEN;
use dreggference_wire::mldsa44::MLDSA44_SIG_LEN;
use dreggference_wire::pq_receipt::{fraud_stmt_digest, PqAttestation};
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_voucher::{TabTickFrame, TAB_TICK_WIRE_BYTES};

use crate::stream_dispute::{SignedStreamReceipt, SIGNED_STREAM_RECEIPT_WIRE_BYTES};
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
/// Client to worker: land the worker's highest verified voucher of one escrow on chain as
/// `CLAIM_PQ_TAB_TICKS` checkpoints (JSON `TabClaimRequest` / `TabClaimResponse`).
pub const OP_CLAIM_TAB: u8 = 7;
/// Client to worker: pre-stage one shared `KskUpload` for multi-row packed `PackedStreamServerLayer`.
pub const OP_STAGE_PACKED_KSK: u8 = 10;
/// Client to worker: execute a multi-row `PackedStreamBatchQuery`, returning `b*`-only
/// `PackedStreamResponse` + `WorkerEd448Signer` receipt + per-row `Dispute58` `DRGD58OP1` open sigs.
pub const OP_QUERY_PACKED_COMPACT: u8 = 11;
/// Client to worker: stream one `108 B` post-quantum `TabTickFrame` (`DTIK0001`), verified in
/// `~114 ns` by `TabTickVerifier` on the server (`0` per-layer EC signatures).
pub const OP_PAY_TAB_TICK: u8 = 12;
/// Client to worker: admit one cold Merkle PayWord voucher (`DVCH0002`) of a registered
/// `UserVault`/`PayChannel`; the response uses the same `16 B` acknowledgement as
/// `OP_PAY_TAB_TICK`.
pub const OP_PAY_CHANNEL_VOUCHER: u8 = 13;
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
        if hdr[12..16] != [0u8; 4] {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "DRGBIN01 reserved header bytes must be zero",
            ));
        }
        let payload_len = u32::from_le_bytes(hdr[8..12].try_into().unwrap()) as usize;
        if payload_len > MAX_FRAME_PAYLOAD {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                format!("DRGBIN01 payload {payload_len} exceeds {MAX_FRAME_PAYLOAD}"),
            ));
        }
        // Grow only as bytes arrive: a header by itself must not reserve a 32 MiB allocation.
        const PAYLOAD_READ_CHUNK: usize = 16 * 1024;
        let mut payload = Vec::new();
        while payload.len() < payload_len {
            let at = payload.len();
            let chunk = PAYLOAD_READ_CHUNK.min(payload_len - at);
            payload.resize(at + chunk, 0);
            r.read_exact(&mut payload[at..])?;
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
/// `count` canonical residues mod `Q_STREAM` from their exact `STREAM_Q_BITS` packing.
fn unpack_q(src: &[u8], count: usize) -> Result<Vec<u64>, NodeError> {
    unpack_bits(src, STREAM_Q_BITS, count)
        .filter(|v| v.iter().all(|&x| x < Q_STREAM))
        .ok_or_else(|| NodeError::Serialization("non-canonical Q_STREAM residues".into()))
}

fn read_arr<const N: usize>(s: &mut &[u8]) -> Result<[u8; N], NodeError> {
    Ok(take(s, N)?.try_into().unwrap())
}

/// Domain tag of the message an escrow payer signs to bind one staged session to its escrow.
pub const SESSION_BIND_DOMAIN: &[u8; 15] = b"DRGSESS/BIND/v2";
const SESSION_PROOF_PAYER: u8 = 1;
const SESSION_PROOF_TICK: u8 = 2;

/// The bytes every staging signature covers. `min_slot` makes an observed bind expire instead of
/// remaining a permanent capability; the key root and session name prevent substitution.
pub fn session_bind_message(
    tab: &[u8; 32],
    session_id: &str,
    ksk_root: &[u8; 32],
    min_slot: u64,
) -> Vec<u8> {
    let sid = session_id.as_bytes();
    let mut msg = Vec::with_capacity(SESSION_BIND_DOMAIN.len() + 32 + 2 + sid.len() + 32 + 8);
    msg.extend_from_slice(SESSION_BIND_DOMAIN);
    msg.extend_from_slice(tab);
    msg.extend_from_slice(&(sid.len() as u16).to_le_bytes());
    msg.extend_from_slice(sid);
    msg.extend_from_slice(ksk_root);
    msg.extend_from_slice(&min_slot.to_le_bytes());
    msg
}

/// How a staging request proves it comes from the holder of an escrow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SessionProof {
    /// Ed25519 signature of the escrow's payer over [`session_bind_message`]. Costs nothing.
    Payer([u8; 64]),
    /// The escrow's next unpaid tick plus the payer signature. A copied bearer tick alone is not
    /// authority to stage a different session or key root.
    Tick {
        tick: TabTickFrame,
        payer_sig: [u8; 64],
    },
}

/// Binds one staged KSK session to the `DRGTAB01` escrow that pays for its queries. Appended to
/// an `OP_STAGE_KSK` / `OP_STAGE_PACKED_KSK` payload after the packed key material.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionBind {
    /// The payer as queries name it: an escrow's `payword_id`, or a `PayChannel`'s address (then
    /// the vault owner signs).
    pub tab: [u8; 32],
    /// Freshness floor signed with the session name and key root.
    pub min_slot: u64,
    pub proof: SessionProof,
}

impl SessionBind {
    /// Offline-compatible bind at slot zero. Network workers with a chain clock reject it as stale.
    pub fn sign_payer(
        tab: [u8; 32],
        session_id: &str,
        ksk_root: &[u8; 32],
        payer: &ed25519_dalek::SigningKey,
    ) -> Self {
        Self::sign_payer_at(tab, session_id, ksk_root, 0, payer)
    }

    /// Bind `session_id`, `ksk_root`, and `min_slot` to `tab` with the payer's key.
    pub fn sign_payer_at(
        tab: [u8; 32],
        session_id: &str,
        ksk_root: &[u8; 32],
        min_slot: u64,
        payer: &ed25519_dalek::SigningKey,
    ) -> Self {
        use ed25519_dalek::Signer;
        let sig = payer.sign(&session_bind_message(&tab, session_id, ksk_root, min_slot));
        Self {
            tab,
            min_slot,
            proof: SessionProof::Payer(sig.to_bytes()),
        }
    }

    /// Pay for staging with the next unpaid tick, while authenticating the same tuple as a
    /// signature-only bind. The worker verifies both before retaining the tick.
    pub fn with_tick(
        tick: TabTickFrame,
        session_id: &str,
        ksk_root: &[u8; 32],
        min_slot: u64,
        payer: &ed25519_dalek::SigningKey,
    ) -> Self {
        use ed25519_dalek::Signer;
        let payer_sig = payer.sign(&session_bind_message(
            &tick.tab_id,
            session_id,
            ksk_root,
            min_slot,
        ));
        Self {
            tab: tick.tab_id,
            min_slot,
            proof: SessionProof::Tick {
                tick,
                payer_sig: payer_sig.to_bytes(),
            },
        }
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 + 8 + 1 + TAB_TICK_WIRE_BYTES + 64);
        out.extend_from_slice(&self.tab);
        out.extend_from_slice(&self.min_slot.to_le_bytes());
        match &self.proof {
            SessionProof::Payer(sig) => {
                out.push(SESSION_PROOF_PAYER);
                out.extend_from_slice(sig);
            }
            SessionProof::Tick { tick, payer_sig } => {
                out.push(SESSION_PROOF_TICK);
                out.extend_from_slice(&tick.to_wire_bytes());
                out.extend_from_slice(payer_sig);
            }
        }
        out
    }

    /// Append this binding to an encoded staging payload.
    pub fn append_to(&self, payload: &mut Vec<u8>) {
        payload.extend_from_slice(&self.encode());
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let tab = read_arr::<32>(&mut src)?;
        let min_slot = read_u64(&mut src)?;
        let proof = match read_u8(&mut src)? {
            SESSION_PROOF_PAYER if src.len() == 64 => SessionProof::Payer(src.try_into().unwrap()),
            SESSION_PROOF_TICK => {
                let tick = decode_pay_tab_tick_req(take(&mut src, TAB_TICK_WIRE_BYTES)?)?;
                let payer_sig = read_arr::<64>(&mut src)?;
                if !src.is_empty() || tick.tab_id != tab {
                    return Err(NodeError::Serialization(
                        "malformed tick session bind or tick names another escrow".into(),
                    ));
                }
                SessionProof::Tick { tick, payer_sig }
            }
            _ => return Err(NodeError::Serialization("malformed session bind".into())),
        };
        Ok(Self { tab, min_slot, proof })
    }

    /// The binding after a staging payload's key material, if any bytes follow it.
    fn decode_trailer(src: &[u8]) -> Result<Option<Self>, NodeError> {
        if src.is_empty() {
            Ok(None)
        } else {
            Self::decode(src).map(Some)
        }
    }
}

/// Signs the session binds of one escrow with its payer's Ed25519 key.
pub struct SessionSigner {
    tab: [u8; 32],
    payer: ed25519_dalek::SigningKey,
}

impl SessionSigner {
    /// `tab` is the escrow's `payword_id`; `payer` is the key the escrow account names as payer.
    pub fn new(tab: [u8; 32], payer: ed25519_dalek::SigningKey) -> Self {
        Self { tab, payer }
    }

    pub fn tab(&self) -> [u8; 32] {
        self.tab
    }

    /// The payer's public key, as the worker must know it to accept these binds.
    pub fn payer(&self) -> [u8; 32] {
        self.payer.verifying_key().to_bytes()
    }

    /// Offline-compatible bind at slot zero. Use [`Self::bind_at`] with a chain slot online.
    pub fn bind(&self, session_id: &str, uploads: &[KskUpload]) -> Result<SessionBind, NodeError> {
        self.bind_at(session_id, uploads, 0)
    }

    /// Bind `session_id`, the key material `uploads`, and a freshness floor to the escrow.
    pub fn bind_at(
        &self,
        session_id: &str,
        uploads: &[KskUpload],
        min_slot: u64,
    ) -> Result<SessionBind, NodeError> {
        let ksk_root = ksk_upload_dispute58_root(uploads)
            .ok_or_else(|| NodeError::Serialization("non-canonical KSK residues".into()))?;
        Ok(SessionBind::sign_payer_at(
            self.tab,
            session_id,
            &ksk_root,
            min_slot,
            &self.payer,
        ))
    }
}

/// Bytes `count` residues occupy at `STREAM_Q_BITS` bits each.
fn packed_q_len(count: usize) -> Result<usize, NodeError> {
    count
        .checked_mul(STREAM_Q_BITS as usize)
        .map(|bits| bits.div_ceil(8))
        .ok_or_else(|| NodeError::Serialization("KSK count overflow".into()))
}

pub struct StageKskBin {
    pub session_id: String,
    pub uploads: Vec<KskUpload>,
    /// The escrow this session is staged for (`None`: an unbilled session).
    pub bind: Option<SessionBind>,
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
        let sid_len = u16::try_from(sid.len())
            .map_err(|_| NodeError::Serialization("session_id too long".into()))?;
        let mut out = Vec::with_capacity(2 + sid.len() + 2 + 1 + 4 + packed.len());
        out.extend_from_slice(&sid_len.to_le_bytes());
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
        let flat = unpack_q(take(&mut src, packed_q_len(count)?)?, count)?;
        let bind = SessionBind::decode_trailer(src)?;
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
            bind,
        })
    }
}

/// `OP_QUERY_COMPACT` request: one stream query billed to the `DRGTAB01` escrow `tab`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryBinReq {
    /// Payer the query is billed to: a `DRGTAB01` escrow's `payword_id`, or a registered
    /// `PayChannel`'s account address (prepaid by `DVCH0002` vouchers). The worker serves it only
    /// if it holds that payer's account.
    pub tab: [u8; 32],
    pub seq: u64,
    pub fee: u64,
    /// Slot floor the worker's receipt must not be dated below.
    pub min_slot: u64,
    pub m_rows: u32,
    pub session_id: Option<String>,
    /// Payer-bound Ed448 authorization. Paid network escrows require it; legacy local embedders
    /// can still construct an unbilled request without one.
    pub qauth: Option<WorkerQueryAuth>,
    /// The `STREAM_Q_BITS`-packed stream query of session `session_id`.
    pub query: Vec<u8>,
}

impl QueryBinReq {
    pub fn encode(&self) -> Result<Vec<u8>, NodeError> {
        let sid = self.session_id.as_deref().unwrap_or("").as_bytes();
        let sid_len = u16::try_from(sid.len())
            .map_err(|_| NodeError::Serialization("query session_id too long".into()))?;
        let query_len = u32::try_from(self.query.len())
            .map_err(|_| NodeError::Serialization("query payload too long".into()))?;
        let mut out = Vec::with_capacity(
            32 + 8 * 3 + 4 + 2 + sid.len() + 4 + self.query.len() + 1 + WORKER_QAUTH_WIRE_BYTES,
        );
        out.extend_from_slice(&self.tab);
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.fee.to_le_bytes());
        out.extend_from_slice(&self.min_slot.to_le_bytes());
        out.extend_from_slice(&self.m_rows.to_le_bytes());
        out.extend_from_slice(&sid_len.to_le_bytes());
        out.extend_from_slice(sid);
        out.extend_from_slice(&query_len.to_le_bytes());
        out.extend_from_slice(&self.query);
        match &self.qauth {
            Some(auth) => {
                out.push(1);
                out.extend_from_slice(&auth.to_bytes());
            }
            None => out.push(0),
        }
        Ok(out)
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let tab = read_arr::<32>(&mut src)?;
        let seq = read_u64(&mut src)?;
        let fee = read_u64(&mut src)?;
        let min_slot = read_u64(&mut src)?;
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
        let qauth = if src.is_empty() {
            None
        } else {
            match read_u8(&mut src)? {
                0 if src.is_empty() => None,
                1 => {
                    let auth = WorkerQueryAuth::from_bytes(take(&mut src, WORKER_QAUTH_WIRE_BYTES)?)
                        .ok_or_else(|| NodeError::Serialization("malformed query QAUTH".into()))?;
                    if !src.is_empty() {
                        return Err(NodeError::Serialization("trailing bytes in QueryBinReq".into()));
                    }
                    Some(auth)
                }
                _ => return Err(NodeError::Serialization("malformed QueryBinReq QAUTH tag".into())),
            }
        };
        Ok(Self {
            tab,
            seq,
            fee,
            min_slot,
            m_rows,
            session_id,
            qauth,
            query,
        })
    }
}

/// **Stream query response**: the worker's `296 B` signed `StreamReceipt`, then `b*` at
/// `STREAM_Q_BITS` bits per coefficient and the `32`-byte `y_root` (`0 B` of `Y`).
pub struct QueryCompactBinResp {
    pub receipt: SignedStreamReceipt,
    pub resp: StreamResponse,
}

impl QueryCompactBinResp {
    pub fn encode(receipt: &SignedStreamReceipt, resp: &StreamResponse) -> Vec<u8> {
        let mut out = Vec::with_capacity(SIGNED_STREAM_RECEIPT_WIRE_BYTES + resp.wire_bytes());
        out.extend_from_slice(&receipt.to_bytes());
        out.extend_from_slice(&resp.to_bytes());
        out
    }

    pub fn decode(mut src: &[u8]) -> Result<Self, NodeError> {
        let receipt = SignedStreamReceipt::from_bytes(take(&mut src, SIGNED_STREAM_RECEIPT_WIRE_BYTES)?)
            .ok_or_else(|| NodeError::Serialization("malformed SignedStreamReceipt".into()))?;
        let resp = StreamResponse::from_bytes(src)
            .ok_or_else(|| NodeError::Serialization("malformed StreamResponse".into()))?;
        Ok(Self { receipt, resp })
    }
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
    /// The escrow this session is staged for (`None`: an unbilled session).
    pub bind: Option<SessionBind>,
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
        let flat = unpack_q(take(&mut src, packed_q_len(count)?)?, count)?;
        let bind = SessionBind::decode_trailer(src)?;
        let b = flat.chunks_exact(ring_n).map(|c| c.to_vec()).collect();
        Ok(Self {
            session_id,
            packed_rows,
            block_cols,
            upload: KskUpload { b },
            bind,
        })
    }
}

/// `OP_QUERY_PACKED_COMPACT` request payload: executes a multi-row [`PackedStreamBatchQuery`]
/// against a prestaged single-KSK session (`OP_STAGE_PACKED_KSK`), binding optional Ed448
/// `WorkerQueryAuth` and `court_id` for standalone `Dispute58` (`DRGD58OP1`) receipts.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QueryPackedCompactBinReq {
    /// `DRGTAB01` escrow the query is billed to (all-zero for an unbilled query).
    pub tab: [u8; 32],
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
            32 + 8 * 2 + 32 + 8 + 2 + sid.len() + 1 + auth_bytes + 4 + q_bytes.len(),
        );
        out.extend_from_slice(&self.tab);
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
        let tab = read_arr::<32>(&mut src)?;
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
            tab,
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
/// (`WorkerEd448Signer::sign_receipt_and_commitment`) attached to a packed query reply. The
/// commitment's `ML-DSA-44` attestation reuses `receipt.pq.pk`; only its signature is on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PackedEd448ReceiptBundle {
    pub receipt: WorkerStreamReceipt,
    pub commitment_sig: [u8; ED448_SIGNATURE_LEN],
    pub commitment_pq_sig: [u8; MLDSA44_SIG_LEN],
    pub epoch: u64,
    pub pq_root: [u8; 32],
}

impl PackedEd448ReceiptBundle {
    /// The `DRGMLJF1` attestation of this bundle's `CorruptStreamColumn` statement.
    pub fn commitment_pq(&self) -> PqAttestation {
        PqAttestation {
            pk: self.receipt.pq.pk,
            signature: self.commitment_pq_sig,
        }
    }

    /// Verify the post-quantum half of the commitment under the key already carried by the receipt.
    /// The classical half and receipt binding are checked by `verify_stream_column_envelope`.
    pub fn verify_commitment_pq(&self) -> bool {
        let stmt = self.receipt.commitment(self.epoch, &self.pq_root);
        self.commitment_pq()
            .verify_fraud_statement(&fraud_stmt_digest(sha256, &stmt.to_bytes()))
    }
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
            WORKER_STREAM_RECEIPT_WIRE_BYTES + ED448_SIGNATURE_LEN + MLDSA44_SIG_LEN + 8 + 32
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
                out.extend_from_slice(&b.commitment_pq_sig);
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
                let commitment_pq_sig = read_arr::<MLDSA44_SIG_LEN>(&mut src)?;
                let epoch = read_u64(&mut src)?;
                let pq_root = read_arr::<32>(&mut src)?;
                Some(PackedEd448ReceiptBundle {
                    receipt,
                    commitment_sig,
                    commitment_pq_sig,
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
    fn frame_header_is_canonical_and_payload_storage_follows_arriving_bytes() {
        let mut hdr = [0u8; FRAME_HEADER_LEN];
        hdr[8..12].copy_from_slice(&(MAX_FRAME_PAYLOAD as u32).to_le_bytes());
        struct HeaderThenEof {
            hdr: [u8; FRAME_HEADER_LEN],
            at: usize,
            largest_payload_read: usize,
        }
        impl Read for HeaderThenEof {
            fn read(&mut self, out: &mut [u8]) -> std::io::Result<usize> {
                if self.at < self.hdr.len() {
                    let n = (self.hdr.len() - self.at).min(out.len());
                    out[..n].copy_from_slice(&self.hdr[self.at..self.at + n]);
                    self.at += n;
                    return Ok(n);
                }
                self.largest_payload_read = self.largest_payload_read.max(out.len());
                Ok(0)
            }
        }
        let mut reader = HeaderThenEof {
            hdr,
            at: 0,
            largest_payload_read: 0,
        };
        assert_eq!(
            DrgBinFrame::read_from(&mut reader).unwrap_err().kind(),
            std::io::ErrorKind::UnexpectedEof
        );
        assert!(
            reader.largest_payload_read <= 16 * 1024,
            "a promising header must not cause one upfront 32 MiB read/allocation"
        );

        hdr[8..12].copy_from_slice(&0u32.to_le_bytes());
        hdr[12] = 1;
        assert_eq!(
            DrgBinFrame::read_from(&mut std::io::Cursor::new(hdr))
                .unwrap_err()
                .kind(),
            std::io::ErrorKind::InvalidData
        );
    }

    #[test]
    fn session_signature_covers_session_key_root_and_slot_for_both_proof_forms() {
        let payer = ed25519_dalek::SigningKey::from_bytes(&[0x29; 32]);
        let vk = payer.verifying_key();
        let bind = SessionBind::sign_payer_at([7; 32], "session-a", &[9; 32], 77, &payer);
        let SessionProof::Payer(sig) = bind.proof else {
            unreachable!()
        };
        let sig = ed25519_dalek::Signature::from_bytes(&sig);
        vk.verify_strict(
            &session_bind_message(&[7; 32], "session-a", &[9; 32], 77),
            &sig,
        )
        .unwrap();
        for (session, root, slot) in [
            ("session-b", [9; 32], 77),
            ("session-a", [8; 32], 77),
            ("session-a", [9; 32], 78),
        ] {
            assert!(vk
                .verify_strict(&session_bind_message(&[7; 32], session, &root, slot), &sig)
                .is_err());
        }

        let tick = SessionBind::with_tick(
            TabTickFrame {
                tab_id: [7; 32],
                allowance_id: [3; 32],
                tick: 1,
                preimage: [4; 32],
            },
            "session-a",
            &[9; 32],
            77,
            &payer,
        );
        let encoded = tick.encode();
        assert!(SessionBind::decode(&encoded[..encoded.len() - 1]).is_err());
        assert_eq!(SessionBind::decode(&encoded).unwrap(), tick);
    }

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
        assert_eq!(dec_ksk.bind, None);
        // Reject trailing bytes and invalid geometry
        let mut bad_ksk = enc_ksk.clone();
        bad_ksk.push(0);
        assert!(StagePackedKskBin::decode(&bad_ksk).is_err());

        // A session bind rides after the key material and survives the round trip.
        let payer = ed25519_dalek::SigningKey::from_bytes(&[0x44; 32]);
        let bind = SessionBind::sign_payer([0xAB; 32], "sess-packed-1", &[0x5C; 32], &payer);
        let mut bound_ksk = enc_ksk.clone();
        bind.append_to(&mut bound_ksk);
        assert_eq!(StagePackedKskBin::decode(&bound_ksk).unwrap().bind, Some(bind.clone()));
        bound_ksk.push(0);
        assert!(StagePackedKskBin::decode(&bound_ksk).is_err());
        let tick_bind = SessionBind::with_tick(
            TabTickFrame {
                tab_id: [0xAB; 32],
                allowance_id: [0xCD; 32],
                tick: 3,
                preimage: [0xEF; 32],
            },
            "sess-packed-1",
            &[0x5C; 32],
            100,
            &payer,
        );
        assert_eq!(SessionBind::decode(&tick_bind.encode()).unwrap(), tick_bind);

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
            tab: [0xAA; 32],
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
            pq: dreggference_wire::pq_receipt::PqAttestation::UNSIGNED,
        }
        .sign(&worker_sk);
        let mut signer = crate::worker_ed448::WorkerEd448Signer::new(worker_sk.clone(), 5, [0x88; 32]);
        let (commitment_sig, commitment_pq) = signer.sign_commitment_pq(&rc).unwrap();
        let resp = QueryPackedCompactBinResp {
            resp: PackedStreamResponse {
                packed_rows: 4,
                n_cols: 4,
                b_star: (0..16u64).map(|i| i * 17).collect(),
                y_root: [0x33; 32],
            },
            ed448_bundle: Some(PackedEd448ReceiptBundle {
                receipt: rc,
                commitment_sig: commitment_sig.0,
                commitment_pq_sig: commitment_pq.signature,
                epoch: 5,
                pq_root: [0x88; 32],
            }),
            per_row_y_roots: vec![[0x51; 32], [0x52; 32], [0x53; 32], [0x54; 32]],
            per_row_d58_open_sigs: vec![[0x61; 64], [0x62; 64], [0x63; 64], [0x64; 64]],
        };
        let enc_resp = resp.encode().unwrap();
        let dec_resp = QueryPackedCompactBinResp::decode(&enc_resp).unwrap();
        assert_eq!(dec_resp, resp);
        let decoded_bundle = dec_resp.ed448_bundle.as_ref().unwrap();
        assert_eq!(decoded_bundle.commitment_pq(), commitment_pq);
        assert_eq!(decoded_bundle.commitment_pq().pk, rc.pq.pk);
        assert!(decoded_bundle.verify_commitment_pq());
        let mut forged = dec_resp.clone();
        forged.ed448_bundle.as_mut().unwrap().commitment_pq_sig[17] ^= 1;
        assert!(!forged.ed448_bundle.as_ref().unwrap().verify_commitment_pq());
        let forged = QueryPackedCompactBinResp::decode(&forged.encode().unwrap()).unwrap();
        assert!(!forged.ed448_bundle.as_ref().unwrap().verify_commitment_pq());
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

    #[test]
    fn oversized_session_ids_are_rejected_instead_of_truncated() {
        let long = "s".repeat(usize::from(u16::MAX) + 1);
        let upload = KskUpload { b: vec![vec![0; 4]] };
        assert!(StageKskBin::encode(&long, &[upload]).is_err());
        let req = QueryBinReq {
            tab: [0; 32],
            seq: 1,
            fee: 1,
            min_slot: 0,
            m_rows: 1,
            session_id: Some(long),
            qauth: None,
            query: Vec::new(),
        };
        assert!(req.encode().is_err());
    }

    #[test]
    fn tab_billed_query_and_signed_receipt_response_roundtrip() {
        let req = QueryBinReq {
            tab: [0xA7; 32],
            seq: 3,
            fee: 77,
            min_slot: 9_000,
            m_rows: 2,
            session_id: Some("sess-1".into()),
            qauth: Some(WorkerQueryAuth::sign(
                [0xA7; 32],
                3,
                [1; 32],
                [2; 32],
                9_000,
                77,
                &Ed448SigningKey::from_seed([0x31; 57]),
            )),
            query: vec![1, 2, 3, 4, 5],
        };
        let enc = req.encode().unwrap();
        assert_eq!(QueryBinReq::decode(&enc).unwrap(), req);
        assert!(QueryBinReq::decode(&enc[..enc.len() - 1]).is_err());
        let mut trailing = enc.clone();
        trailing.push(0);
        assert!(QueryBinReq::decode(&trailing).is_err());

        let worker_sk = ed25519_dalek::SigningKey::from_bytes(&[0x42; 32]);
        let receipt = SignedStreamReceipt::sign(
            dreggference_wire::receipt::StreamReceipt {
                tab: req.tab,
                worker: worker_sk.verifying_key().to_bytes(),
                model_id: 5,
                matrix_idx: 0,
                m_rows: 2,
                seq: 3,
                issued_slot: 9_000,
                query_root: [0x11; 32],
                ksk_root: [0x22; 32],
                y_root: [0x33; 32],
                b_star_root: [0x44; 32],
                fee: 77,
            },
            &worker_sk,
        );
        let resp = StreamResponse {
            rows: 2,
            n_cols: 3,
            b_star: (0..6u64).map(|i| i * 31).collect(),
            y_root: [0x55; 32],
        };
        let wire = QueryCompactBinResp::encode(&receipt, &resp);
        let dec = QueryCompactBinResp::decode(&wire).unwrap();
        assert_eq!(dec.receipt, receipt);
        assert!(dec.receipt.verify_worker_sig());
        assert_eq!((dec.resp.rows, dec.resp.n_cols, &dec.resp.b_star), (2, 3, &resp.b_star));
        assert!(QueryCompactBinResp::decode(&wire[..SIGNED_STREAM_RECEIPT_WIRE_BYTES - 1]).is_err());
    }
}

