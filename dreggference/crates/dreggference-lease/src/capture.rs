//! Framing for the paid, single-row Everyday80 DPW stream. The buyer
//! verifies responses before counting them. This transport independently
//! computes the ordered prefix from receipt bodies to compare with its
//! callback. Authentication and arithmetic replay belong to the verifier.
use anyhow::{ensure, Context, Result};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::VecDeque;
use std::io::{Read, Write};

const FRAME_MAX: usize = 8 << 20;
const FIELD_MAX: usize = 1 << 20;
const REQUEST: &[u8] = b"DWW/R1/REQUEST/v1";
const KSK: usize = 2048 * 8 * 58 / 8;
const QAUTH: usize = 291;
const BODY: usize = 289;
const PQ_KEY: usize = 1312;
const COMPACT: usize = BODY + 114 + 2420;
const WORKER_RECEIPT: usize = 315;

fn take<'a>(input: &mut &'a [u8], size: usize) -> Result<&'a [u8]> {
    let (field, rest) = input.split_at_checked(size).context("short R1 field")?;
    *input = rest;
    Ok(field)
}

fn array<const N: usize>(bytes: &[u8]) -> Result<[u8; N]> {
    bytes.try_into().context("invalid R1 field length")
}

fn u64_at(input: &[u8], at: usize) -> Result<u64> {
    Ok(u64::from_le_bytes(array(
        input.get(at..at + 8).context("short R1 u64")?,
    )?))
}

fn u32_at(input: &[u8], at: usize) -> Result<usize> {
    Ok(u32::from_le_bytes(array(input.get(at..at + 4).context("short R1 u32")?)?) as usize)
}

fn field<'a>(input: &mut &'a [u8]) -> Result<&'a [u8]> {
    let len = u32::from_le_bytes(array(take(input, 4)?)?) as usize;
    ensure!((1..=FIELD_MAX).contains(&len), "invalid R1 field size");
    take(input, len)
}

fn decode(s: &str, limit: usize) -> Result<Vec<u8>> {
    ensure!(s.len() <= limit * 2 && !s.is_empty(), "invalid R1 hex size");
    Ok(hex::decode(s)?)
}

pub struct Frame {
    pub opcode: u32,
    pub payload: Vec<u8>,
}

pub fn hello_request() -> Frame {
    Frame {
        opcode: 1,
        payload: 1u32.to_le_bytes().to_vec(),
    }
}

impl Frame {
    pub fn read(reader: &mut impl Read) -> Result<Self> {
        let mut header = [0u8; 16];
        reader.read_exact(&mut header)?;
        ensure!(&header[..4] == b"DPW1", "invalid DPW1 header");
        let opcode = u32::from_le_bytes(array(&header[4..8])?);
        let size = usize::try_from(u64_at(&header, 8)?)?;
        ensure!((1..=FRAME_MAX).contains(&size), "invalid DPW1 length");
        let mut payload = vec![0u8; size];
        reader.read_exact(&mut payload)?;
        Ok(Self { opcode, payload })
    }

    pub fn write(&self, writer: &mut impl Write) -> Result<()> {
        ensure!(
            (1..=FRAME_MAX).contains(&self.payload.len()),
            "invalid DPW1 length"
        );
        writer.write_all(b"DPW1")?;
        writer.write_all(&self.opcode.to_le_bytes())?;
        writer.write_all(&(self.payload.len() as u64).to_le_bytes())?;
        writer.write_all(&self.payload)?;
        writer.flush()?;
        Ok(())
    }
}

/// One request per barrier. The native signed query has fee zero, with a
/// separate offer for each group of 24 projections.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Request {
    pub seq: u64,
    pub qauth_wire_hex: String,
    pub query_wire_hex: String,
    pub ksk_wire_hex: String,
}

fn check_request(qa: &[u8], query: &[u8], ksk_len: usize) -> Result<u64> {
    ensure!(
        qa.len() == QAUTH && ksk_len == KSK,
        "wrong QAUTH or KSK size"
    );
    let seq = u64_at(qa, 32)?;
    ensure!(
        (1..=96).contains(&seq) && u64_at(qa, 112)? == 0,
        "wrong sequence or fee"
    );
    let k = u32_at(query, 12)?;
    ensure!(
        k != 0 && k <= FIELD_MAX / 7 && query.len() == 24 + (k * 58).div_ceil(8),
        "wrong query length"
    );
    ensure!(
        u64_at(query, 0)? == seq - 1
            && u32_at(query, 8)? == 1
            && u32_at(query, 16)? == k.min(2048)
            && u32_at(query, 20)? == 2048,
        "wrong R1 layer or geometry"
    );
    Ok(seq)
}

impl Request {
    fn from_parts(qa: &[u8], query: &[u8], ksk_hex: String) -> Result<Self> {
        Ok(Self {
            seq: check_request(qa, query, ksk_hex.len() / 2)?,
            qauth_wire_hex: hex::encode(qa),
            query_wire_hex: hex::encode(query),
            ksk_wire_hex: ksk_hex,
        })
    }

    pub fn parse(wire: &[u8]) -> Result<Self> {
        let mut bytes = wire
            .strip_prefix(REQUEST)
            .context("wrong R1 request domain")?;
        let request = Self::from_parts(
            field(&mut bytes)?,
            field(&mut bytes)?,
            hex::encode(field(&mut bytes)?),
        )?;
        ensure!(bytes.is_empty(), "trailing R1 request bytes");
        Ok(request)
    }

    pub fn qauth(&self) -> Result<[u8; QAUTH]> {
        let qa = array(&decode(&self.qauth_wire_hex, QAUTH)?)?;
        ensure!(u64_at(&qa, 32)? == self.seq, "wrong QAUTH sequence");
        Ok(qa)
    }

    pub fn channel(&self) -> Result<[u8; 32]> {
        array(&self.qauth()?[..32])
    }

    pub fn wire(&self) -> Result<Vec<u8>> {
        let qa = self.qauth()?;
        let query = decode(&self.query_wire_hex, FIELD_MAX)?;
        let ksk = decode(&self.ksk_wire_hex, KSK)?;
        check_request(&qa, &query, ksk.len())?;
        let mut result =
            Vec::with_capacity(REQUEST.len() + 12 + qa.len() + query.len() + ksk.len());
        result.extend_from_slice(REQUEST);
        for part in [&qa[..], &query, &ksk] {
            result.extend_from_slice(&(part.len() as u32).to_le_bytes());
            result.extend_from_slice(part);
        }
        Ok(result)
    }

    pub fn digest(&self) -> Result<[u8; 32]> {
        Ok(Sha256::digest(self.wire()?).into())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Reply {
    pub seq: u64,
    pub response_wire_hex: String,
    pub receipt_wire_hex: String,
}

impl Reply {
    pub fn response(&self) -> Result<Vec<u8>> {
        let bytes = decode(&self.response_wire_hex, FIELD_MAX)?;
        Self::check_shape(&bytes)?;
        Ok(bytes)
    }

    fn check_shape(bytes: &[u8]) -> Result<()> {
        let cols = u32_at(bytes, 4)?;
        ensure!(
            u32_at(bytes, 0)? == 1
                && cols != 0
                && cols <= FIELD_MAX / 7
                && bytes.len() == 40 + (cols * 58).div_ceil(8),
            "wrong packed R1 response shape"
        );
        Ok(())
    }
}

/// One message from NativeConditionalRequest. Its voucher is private until
/// the approved publication. Send the ACK only after the wallet commits
/// custody and the worker has durably accepted the matching reservation.
pub struct Authorization {
    pub tick: u32,
    pub request: Vec<u8>,
    pub voucher: [u8; 108],
    pub prefix: [u8; 32],
}

impl Authorization {
    pub fn read(reader: &mut impl Read) -> Result<Self> {
        let mut header = [0u8; 16];
        reader.read_exact(&mut header)?;
        ensure!(&header[..8] == b"DWWCRQ01", "wrong callback domain");
        let tick = u32::from_le_bytes(array(&header[8..12])?);
        let size = u32_at(&header, 12)?;
        ensure!(
            matches!(tick, 1 | 2) && (1..=FIELD_MAX).contains(&size),
            "invalid callback header"
        );
        let mut request = vec![0; size];
        reader.read_exact(&mut request)?;
        let decoded = Request::parse(&request)?;
        ensure!(
            decoded.seq == 24 * u64::from(tick),
            "query and voucher ticks disagree"
        );
        let mut voucher = [0; 108];
        let mut prefix = [0; 32];
        reader.read_exact(&mut voucher)?;
        reader.read_exact(&mut prefix)?;
        ensure!(
            &voucher[..8] == b"DTIK0001" && voucher[72..76] == tick.to_le_bytes(),
            "wrong DTIK frame"
        );
        Ok(Self {
            tick,
            request,
            voucher,
            prefix,
        })
    }

    pub fn ack(&self, writer: &mut impl Write) -> Result<()> {
        writer.write_all(&[1])?;
        writer.write_all(&Sha256::digest(&self.request))?;
        writer.flush()?;
        Ok(())
    }
}

enum Pending {
    Hello,
    Register,
    Stage,
    Query {
        auth: Box<[u8; QAUTH]>,
        payload_digest: [u8; 32],
    },
}

struct Hello {
    worker: [u8; 57],
    pin: [u8; 32],
    key: [u8; PQ_KEY],
}

impl Hello {
    fn parse(body: &[u8]) -> Result<Self> {
        let n = u32_at(body, 0)?;
        ensure!(
            n <= 4096 && body.len() == 4 + n + 57 + 32 + 32 + PQ_KEY,
            "invalid HELLO size"
        );
        let mut tail = &body[4 + n..];
        let worker = array(take(&mut tail, 57)?)?;
        take(&mut tail, 32)?; // optional manifest commitment
        let pin = array(take(&mut tail, 32)?)?;
        let key = array(tail)?;
        ensure!(
            pin == <[u8; 32]>::from(Sha256::digest(key)),
            "HELLO key mismatch"
        );
        Ok(Self { worker, pin, key })
    }
}

/// Tracks one 96-projection token, including pipelined registrations.
/// Discard this instance and its connection after any parse error.
pub struct Capture {
    pending: VecDeque<Pending>,
    hello: Option<Hello>,
    // Encode the shared KSK once for a 96-query session.
    ksk_hex: Option<String>,
    queries: u64,
    prefix: [u8; 32],
}

impl Capture {
    pub fn new() -> Self {
        Self {
            pending: VecDeque::new(),
            hello: None,
            ksk_hex: None,
            queries: 0,
            prefix: Sha256::digest(b"DWW/R1/ACCEPTED/v1").into(),
        }
    }

    pub fn identity(&self) -> Result<([u8; 57], [u8; 32])> {
        let hello = self.hello.as_ref().context("missing HELLO")?;
        Ok((hello.worker, hello.pin))
    }

    pub fn prefix(&self) -> [u8; 32] {
        self.prefix
    }

    pub fn request(&mut self, frame: &Frame) -> Result<Option<Request>> {
        let body = frame.payload.as_slice();
        ensure!(
            self.pending.len() < 128,
            "too many outstanding DPW requests"
        );
        let mut result = None;
        let pending = match frame.opcode {
            1 => {
                ensure!(
                    self.hello.is_none()
                        && self.pending.is_empty()
                        && (body == [1, 0, 0, 0] || body == [1, 0, 0, 0, 1, 0, 0, 0]),
                    "bad HELLO"
                );
                Pending::Hello
            }
            18 => {
                ensure!(
                    self.hello.is_some() && self.ksk_hex.is_none(),
                    "registration out of order"
                );
                Pending::Register
            }
            14 => {
                ensure!(
                    self.hello.is_some() && self.ksk_hex.is_none() && body.len() == 61 + KSK,
                    "bad or repeated KSK"
                );
                ensure!(
                    u64_at(body, 0)? == 1
                        && u32_at(body, 8)? == 2048
                        && u32_at(body, 12)? == 8
                        && u32_at(body, 16)? == 8
                        && body[20] == 1
                        && &body[21..53] == b"dreggference/stream-reinspire/v1"
                        && u32_at(body, 53)? == 1
                        && u32_at(body, 57)? == 0,
                    "wrong R1 parameters"
                );
                self.ksk_hex = Some(hex::encode(&body[61..]));
                Pending::Stage
            }
            19 => {
                let ksk = self.ksk_hex.as_ref().context("query before KSK")?;
                ensure!(
                    body.len() >= 16
                        && body[..4] == [0, 1, 0, 0]
                        && u64_at(body, 4)? == 0
                        && u32_at(body, 12)? == body.len() - 16,
                    "invalid R1 barrier"
                );
                let inner = &body[16..];
                ensure!(
                    inner.len() > 323
                        && self.queries < 96
                        && u64_at(inner, 0)? == 1
                        && u64_at(inner, 8)? == self.queries + 1
                        && inner[16..20] == [0, 7, 1, 3]
                        && u32_at(inner, 311)? == 0
                        && u32_at(inner, 315)? == 1
                        && u32_at(inner, 319)? == inner.len() - 323,
                    "invalid inline R1 query"
                );
                let request = Request::from_parts(&inner[20..311], &inner[323..], ksk.clone())?;
                ensure!(request.seq == self.queries + 1, "out-of-order request");
                self.queries = request.seq;
                let auth = Box::new(array(&inner[20..311])?);
                result = Some(request);
                Pending::Query {
                    auth,
                    payload_digest: Sha256::digest(inner).into(),
                }
            }
            _ => anyhow::bail!("unexpected paid R1 opcode {}", frame.opcode),
        };
        self.pending.push_back(pending);
        Ok(result)
    }

    pub fn reply(&mut self, frame: &Frame) -> Result<Option<Reply>> {
        ensure!(frame.opcode == 100, "worker rejected DPW frame");
        let body = frame.payload.as_slice();
        let pending = self.pending.pop_front().context("unsolicited DPW reply")?;
        let (auth, request_digest) = match pending {
            Pending::Hello => {
                self.hello = Some(Hello::parse(body)?);
                return Ok(None);
            }
            Pending::Register => return Ok(None),
            Pending::Stage => {
                ensure!(body.len() == 44, "wrong KSK reply size");
                return Ok(None);
            }
            Pending::Query {
                auth,
                payload_digest,
            } => (auth, payload_digest),
        };
        let hello = self
            .hello
            .as_ref()
            .context("query response without HELLO")?;
        ensure!(
            body.len() >= 24 && body[..4] == [0, 1, 0, 0] && u32_at(body, 20)? == body.len() - 24,
            "invalid reply barrier"
        );
        let mut sub = &body[24..];
        take(&mut sub, 24)?; // timing counters
        let response = field(&mut sub)?;
        Reply::check_shape(response)?;
        ensure!(take(&mut sub, 2)? == [1, 0], "wrong row count");
        take(&mut sub, 32)?; // per-row Y root, independently recomputed on replay
        let worker = take(&mut sub, WORKER_RECEIPT)?;
        let seq = u64_at(&auth[..], 32)?;
        let star: [u8; 32] = Sha256::digest(&response[8..response.len() - 32]).into();
        ensure!(
            worker[40..72] == request_digest
                && worker[144..201] == hello.worker
                && worker[72..104] == star
                && u64_at(worker, 32)? == seq - 1,
            "worker receipt on different request"
        );
        ensure!(
            take(&mut sub, 1)? == [2] && sub.len() == COMPACT,
            "expected compact stream receipt"
        );
        ensure!(
            sub[..32] == auth[..32]
                && sub[32..89] == hello.worker
                && u64_at(sub, 89)? == 1
                && u32_at(sub, 97)? as u64 == seq - 1
                && u32_at(sub, 101)? == 1
                && u64_at(sub, 105)? == seq
                && sub[121..185] == auth[40..104]
                && sub[185..217] == response[response.len() - 32..]
                && sub[249..257] == auth[112..120]
                && sub[257..BODY] == hello.pin,
            "wrong stream receipt identity"
        );
        let mut full = Vec::with_capacity(COMPACT + PQ_KEY);
        full.extend_from_slice(&sub[..BODY + 114]);
        full.extend_from_slice(&hello.key);
        full.extend_from_slice(&sub[BODY + 114..]);
        let reply = Reply {
            seq,
            response_wire_hex: hex::encode(response),
            receipt_wire_hex: hex::encode(full),
        };
        let digest = Sha256::new()
            .chain_update(b"DRGCHN/SRCPT/v2")
            .chain_update(&sub[..BODY])
            .finalize();
        self.prefix = Sha256::new()
            .chain_update(b"DWW/R1/PREFIX/v1")
            .chain_update(self.prefix)
            .chain_update(digest)
            .finalize()
            .into();
        Ok(Some(reply))
    }
}

impl Default for Capture {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn framed_reads_are_bounded_and_preserve_next_message() -> Result<()> {
        let mut buffer = Vec::new();
        hello_request().write(&mut buffer)?;
        hello_request().write(&mut buffer)?;
        let mut input = std::io::BufReader::with_capacity(1, buffer.as_slice());
        for _ in 0..2 {
            let frame = Frame::read(&mut input)?;
            assert_eq!(frame.opcode, 1);
            assert_eq!(frame.payload, hello_request().payload);
        }
        assert!(Frame::read(&mut input).is_err());
        assert!(Frame::read(&mut &buffer[..19]).is_err());
        buffer[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(Frame::read(&mut &buffer[..]).is_err());
        Ok(())
    }

    fn authorization_bytes(request: &Request, prefix: [u8; 32]) -> Result<Vec<u8>> {
        let wire = request.wire()?;
        let mut frame = b"DWWCRQ01".to_vec();
        frame.extend_from_slice(&1u32.to_le_bytes());
        frame.extend_from_slice(&(wire.len() as u32).to_le_bytes());
        frame.extend_from_slice(&wire);
        let mut voucher = [0u8; 108];
        voucher[..8].copy_from_slice(b"DTIK0001");
        voucher[72] = 1;
        frame.extend_from_slice(&voucher);
        frame.extend_from_slice(&prefix);
        Ok(frame)
    }

    #[test]
    fn ack_binds_all_three_request_components() -> Result<()> {
        let mut qa = [3u8; QAUTH];
        qa[32..40].copy_from_slice(&24u64.to_le_bytes());
        qa[112..120].fill(0);
        let mut query = vec![0u8; 24 + 2048 * 58 / 8];
        query[..8].copy_from_slice(&23u64.to_le_bytes());
        query[8..12].copy_from_slice(&1u32.to_le_bytes());
        for at in [12, 16, 20] {
            query[at..at + 4].copy_from_slice(&2048u32.to_le_bytes());
        }
        let request = Request::from_parts(&qa, &query, hex::encode(vec![0; KSK]))?;
        let mut data = authorization_bytes(&request, [9; 32])?;
        let auth = Authorization::read(&mut &data[..])?;
        let mut ack = Vec::new();
        auth.ack(&mut ack)?;
        assert_eq!(ack.len(), 33);
        assert_eq!(ack[0], 1);
        assert_eq!(auth.prefix, [9; 32]);
        assert_eq!(&ack[1..], request.digest()?);
        for index in [0, 1, 2] {
            let mut other = request.clone();
            let parts = [
                &mut other.qauth_wire_hex,
                &mut other.query_wire_hex,
                &mut other.ksk_wire_hex,
            ];
            let last = parts[index].len() - 2;
            parts[index].replace_range(last.., "aa");
            assert_ne!(&ack[1..], other.digest()?);
        }
        // Tick two cannot buy query 24, even with consistent envelope labels.
        data[8] = 2;
        let pos = data.len() - 32 - 108 + 72;
        data[pos] = 2;
        assert!(Authorization::read(&mut &data[..]).is_err());
        let mut bad = request.wire()?;
        bad.push(0);
        assert!(Request::parse(&bad).is_err());
        Ok(())
    }

    /// Regression from the private R1 cut, including both raw DPW1 directions.
    /// Only the last two requests are retained in this pre-existing capture.
    #[test]
    #[ignore = "set DWW_R1_CAPTURE to a private directory containing raw DPW1 frames 23 and 24"]
    fn actual_receipts() -> Result<()> {
        let root =
            std::path::PathBuf::from(std::env::var_os("DWW_R1_CAPTURE").context("capture path")?);
        let read = |name: &str| -> Result<serde_json::Value> {
            Ok(serde_json::from_slice(&std::fs::read(root.join(name))?)?)
        };
        let pins = read("pins.json")?;
        let bytes = |j: &serde_json::Value, field: &str| -> Result<Vec<u8>> {
            Ok(hex::decode(j[field].as_str().context("missing field")?)?)
        };
        let req23 = read("request-23.json")?;
        let ans23 = read("receipt-23.json")?;
        let req24 = read("request.json")?;
        let ans24 = read("receipt.json")?;
        let mut hello = 0u32.to_le_bytes().to_vec();
        hello.extend(bytes(&pins, "worker_ed448")?);
        hello.extend([0u8; 32]);
        hello.extend(bytes(&pins, "mldsa44_pin")?);
        hello.extend(bytes(&ans23, "hello_mldsa44_pk_hex")?);
        let start = || -> Result<Capture> {
            let mut capture = Capture::new();
            capture.request(&hello_request())?;
            capture.reply(&Frame {
                opcode: 100,
                payload: hello.clone(),
            })?;
            capture.request(&Frame {
                opcode: 14,
                payload: bytes(&req23, "stage_payload_hex")?,
            })?;
            capture.reply(&Frame {
                opcode: 100,
                payload: vec![0; 44],
            })?;
            capture.queries = 22; // The earlier 22 were not retained.
            Ok(capture)
        };
        let mut c = start()?;
        let mut expected_prefix = c.prefix();
        for (req, ans) in [(&req23, &ans23), (&req24, &ans24)] {
            let f = Frame::read(&mut bytes(req, "request_frame_hex")?.as_slice())?;
            let request = c.request(&f)?.context("missing request")?;
            assert_eq!(request.qauth_wire_hex, req["qauth_wire_hex"]);
            assert_eq!(request.query_wire_hex, req["query_wire_hex"]);
            assert_eq!(request.ksk_wire_hex, req["ksk_wire_hex"]);
            let wire = request.wire()?;
            assert_eq!(Request::parse(&wire)?, request);
            let auth = Authorization::read(
                &mut authorization_bytes(&request, expected_prefix)?.as_slice(),
            );
            assert_eq!(auth.is_ok(), request.seq == 24);
            let a = Frame::read(&mut bytes(ans, "reply_frame_hex")?.as_slice())?;
            let reply = c.reply(&a)?.context("missing reply")?;
            assert_eq!(reply.seq, request.seq);
            assert_eq!(reply.response_wire_hex, ans["response_wire_hex"]);
            assert_eq!(reply.receipt_wire_hex, ans["receipt_wire_hex"]);
            let original = bytes(&pins, "request_sha256")?;
            assert_eq!(request.digest()? == original.as_slice(), request.seq == 24);
            let old_receipt = bytes(ans, "receipt_wire_hex")?;
            let digest = Sha256::digest([&b"DRGCHN/SRCPT/v2"[..], &old_receipt[..289]].concat());
            expected_prefix =
                Sha256::digest([&b"DWW/R1/PREFIX/v1"[..], &expected_prefix, &digest].concat())
                    .into();
            assert_eq!(c.prefix(), expected_prefix);
        }
        let mut wrong = start()?;
        wrong.request(&Frame::read(
            &mut bytes(&req23, "request_frame_hex")?.as_slice(),
        )?)?;
        assert!(wrong
            .reply(&Frame::read(
                &mut bytes(&ans24, "reply_frame_hex")?.as_slice()
            )?)
            .is_err());
        let mut changed = start()?;
        changed.request(&Frame::read(
            &mut bytes(&req23, "request_frame_hex")?.as_slice(),
        )?)?;
        let mut answer = Frame::read(&mut bytes(&ans23, "reply_frame_hex")?.as_slice())?;
        answer.payload[24 + 24 + 4 + 8] ^= 1; // first packed b* byte
        let prior = changed.prefix();
        assert!(changed.reply(&answer).is_err());
        assert_eq!(changed.prefix(), prior);
        Ok(())
    }
}
