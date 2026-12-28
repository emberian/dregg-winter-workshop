// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public-request uncooperative HTTPS `Move::Fulfil` for `ClosingBook` lane 18 (`StateAbi ⟨4, 17⟩`,
//! Lean `PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook`).
//!
//! Registered as `shapes[1]` in `ProvenKey { shapes, terms, asset: 0 }.bound_vk()` alongside
//! `SovereignBook` (`shapes[0]`).
//!
//! `PublicCall::new` checks the template for private ranges before registration.
//! The program checks the committed public-only flag and signed template digest.
//! It opens the response with the server traffic secret. The witness has no
//! client traffic secret or request-record fields.

use std::sync::OnceLock;

use dsig_field::keccak::keccak_f;
use panzk_zktls::pqtlsn_receipt::{
    self as tls, NotarizedFact, PqtlsnKeccak, SeatSignature, SUITE_CHACHA20_POLY1305_SHA256,
    pqtlsn_wire::{
        self,
        statement::{ENGINE_AUTHENTICATED, Release, SHARED_LEN},
    },
};

use super::call::{self, Notary, answer_words};
use super::{Agent, Ask, Digest, Due, Letter, Terms, Way};
use super::digest::{of_words, tag};
use crate::mldsa_book::quorum;
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::claims::Claim;
use crate::solana_squared::step::closing::{Place, ProvenKey, ProvenLeg};
use crate::solana_squared::step::last_wire::{LastOpening, LastWireProof};
use crate::solana_squared::step::{Root, StepError, chain, h, wide};
use crate::verifier_machine::Descriptor;
use crate::witnessed_call::{self as wc, CallSide, Direction};
use crate::witnessed_response::PathSeg;

/// Verifier descriptor directory under `artifacts/sem_vm/verifier/`.
pub const SHAPE: &str = "agent-fulfil";
const FUEL: u64 = 1 << 40;
const MAX_PATH: usize = 8;
const MAX_KEY_BYTES: usize = 32;

/// Fixed heap offsets (matching `PanZk.Zkvm.SolanaSquared.Sovereign.FulfilBook`).
const C_TERMS: usize = 0;
const C_TX: usize = 14;
const C_AT: usize = 16;
const C_ME: usize = 18;
const C_INST: usize = 20;
const C_OLD: usize = 22;
const C_NEW: usize = 42;
const C_ARG: usize = 62;
const C_X: usize = 64;
const C_SALT: usize = 72;
const C_KEEPER: usize = 74;
const C_CALL: usize = 76;
const C_FULFIL: usize = 88;
const C_JSON_ARG: usize = 90;
const C_WORDS_DG: usize = 92;
const C_CTX_BUF: usize = 96;
const C_CTX_OUT: usize = 113;
const C_SATS_OUT: usize = 135;
const C_RESP_OUT: usize = 146;
const C_FREE: usize = 157;

/// The emitted 30-region `StateAbi ⟨4, 17⟩` public-request `Move::Fulfil` book.
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!(
            "../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_agent_fulfil.semstate"
        ))
        .expect("the emitted agent fulfil book loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        b
    })
}

/// Pack 32 bytes little-endian into 4 words.
fn words32(b: &[u8; 32]) -> Root {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Encode one `PathSeg` as `(tag, param, key_words[4])` matching `AgentFulfilBook.lean`.
fn encode_path_seg(seg: &PathSeg) -> Result<(u64, u64, Root), String> {
    match seg {
        PathSeg::Key(k) => {
            if k.len() > MAX_KEY_BYTES {
                return Err(format!("JSON path key exceeds {MAX_KEY_BYTES} bytes"));
            }
            let mut buf = [0u8; 32];
            buf[..k.len()].copy_from_slice(k);
            Ok((1, k.len() as u64, words32(&buf)))
        }
        PathSeg::Idx(i) if *i <= u64::from(u32::MAX) => Ok((2, *i, [0; 4])),
        PathSeg::Idx(_) => Err("JSON array index exceeds 32 bits".into()),
    }
}

fn path_seg_dg(seg: &PathSeg) -> Result<Root, String> {
    let (tag_w, param, key_w) = encode_path_seg(seg)?;
    Ok(chain(&[[tag_w, param, 0, 0], key_w]))
}

/// A public-request uncooperative HTTPS call registered for transparent ClosingBook lane 18.
///
/// Enforces `request_has_secret == false` at construction time: any request template with a
/// private/redacted byte range is explicitly refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicCall {
    notary: Notary,
    path: Vec<PathSeg>,
    /// Always `false` for admitted `PublicCall`s; kept explicit so callers can assert the boundary.
    request_has_secret: bool,
}

impl PublicCall {
    /// Register a public-request HTTPS call from a `Notary` policy, the encoded `pqtlsn` request
    /// template list, and a JSON extraction path.
    ///
    /// Refuses any template with private ranges (`CATS_0` / redacted headers or body).
    pub fn new(notary: Notary, request_template: &[u8], path: Vec<PathSeg>) -> Result<Self, String> {
        if !notary.valid() {
            return Err("invalid pqtlsn notary quorum".into());
        }
        let tmpl_digest = pqtlsn_wire::template::list_digest(&PqtlsnKeccak, request_template)
            .ok_or("malformed pqtlsn request template list")?;
        if tmpl_digest != notary.template {
            return Err("request template bytes do not match notary.template digest".into());
        }
        let decoded = pqtlsn_wire::template::decode_list(request_template)
            .map_err(|e| format!("invalid pqtlsn request template list: {e:?}"))?;
        if decoded.is_empty() {
            return Err("empty pqtlsn request template list".into());
        }
        if decoded.iter().any(|r| !r.private.is_empty()) {
            return Err(
                "private-header / CATS_0 requests are refused on transparent ClosingBook lane 18 \
                 until a hiding SemVM child receiver exists; use Call::prove_receipt under SemHidingPolicy"
                    .into(),
            );
        }
        if path.is_empty() || path.len() > MAX_PATH {
            return Err(format!("JSON path length must be in 1..={MAX_PATH}"));
        }
        for seg in &path {
            let _ = encode_path_seg(seg)?;
        }
        Ok(Self { notary, path, request_has_secret: false })
    }

    /// The six blocks committed by [`Self::root`] (Lean `cCall 0..5`).
    pub fn blocks(&self) -> Result<[Root; 6], String> {
        if self.request_has_secret {
            return Err("private-header / CATS_0 call refused on transparent lane 18".into());
        }
        let path_dgs: Vec<Root> = self.path.iter().map(path_seg_dg).collect::<Result<_, _>>()?;
        Ok([
            tag(9, self.notary.pins.len() as u64, u64::from(self.notary.threshold)),
            words32(&tls::seat_pins_digest(&self.notary.pins)),
            words32(&self.notary.server_id),
            words32(&self.notary.template),
            [u64::from(self.notary.group), 1, self.path.len() as u64, 0],
            chain(&path_dgs),
        ])
    }

    pub fn root(&self) -> Result<Root, String> {
        Ok(chain(&self.blocks()?))
    }

    /// The 50-byte `request` digest placed in `Does::Ask` and `Due.to`.
    pub fn digest(&self) -> Result<Digest, String> {
        Ok(wide(&self.root()?))
    }
}

/// Prover witness for a public-request HTTPS `Move::Fulfil`.
///
/// Intentionally holds **no `CATS_0` and no request records**: only `SATS_0`, server response
/// records, the signed 387-byte `SharedRelayed` statement, and `(t, N)` ML-DSA-87 quorum signatures.
#[derive(Clone, Debug)]
pub struct PublicFulfilWitness {
    pub call: PublicCall,
    pub ask: Ask,
    pub keeper: Root,
    pub statement: Vec<u8>,
    pub signatures: Vec<SeatSignature>,
    /// Server application traffic secret `SATS_0` (never `CATS_0`!).
    pub sats: [u8; 32],
    /// Server TLS 1.3 ciphertext records.
    pub response_records: Vec<Vec<u8>>,
}

impl PublicFulfilWitness {
    /// Validate a real `pqtlsn` receipt against `anchors` and `call`, refusing any private request
    /// template (`CATS_0` / redacted header), and extract ONLY `SATS_0` + server response records.
    pub fn from_receipt(
        call: PublicCall,
        me: &Root,
        ask: Ask,
        keeper: Root,
        receipt: &[u8],
        anchors: &[Vec<u8>],
    ) -> Result<Self, String> {
        if call.request_has_secret {
            return Err("private-header / CATS_0 call refused on transparent lane 18".into());
        }
        let v = tls::verify_receipt(receipt, &call.notary.pins).map_err(|e| format!("{e:?}"))?;
        tls::verify_chain(&v, anchors).map_err(|e| format!("{e:?}"))?;
        if v.requests.iter().any(|r| !r.private.is_empty()) {
            return Err(
                "pqtlsn receipt has private request ranges (CATS_0 secret); refused on transparent lane 18"
                    .into(),
            );
        }
        let sats = v.receipt.disclosed_sats.as_deref()
            .ok_or("pqtlsn receipt does not disclose SATS_0")?
            .try_into().map_err(|_| "invalid SATS_0 length")?;
        let sigs = NotarizedFact::of(&v).signatures;
        let expected_ctx = call::context(&wide(me), &ask, &call.digest()?, &wide(&keeper));
        call.notary.check(&v.statement_bytes, expected_ctx)?;
        Ok(Self {
            call,
            ask,
            keeper,
            statement: v.statement_bytes,
            signatures: sigs,
            sats,
            response_records: v.receipt.response_records,
        })
    }
}

/// Extract the original JSON token at `path` from an HTTP/1.1 `Content-Length` 200 OK response.
pub fn extract_http_json_value(http: &[u8], path: &[PathSeg]) -> Result<Vec<u8>, String> {
    if path.is_empty() || path.len() > MAX_PATH {
        return Err(format!("JSON path length must be in 1..={MAX_PATH}"));
    }
    for seg in path {
        encode_path_seg(seg)?;
    }
    if !http.starts_with(b"HTTP/1.1 200 ") {
        return Err("response does not begin with HTTP/1.1 200 ".into());
    }
    let head_end = http
        .windows(4)
        .position(|w| w == b"\r\n\r\n")
        .ok_or("missing HTTP header terminator")?;
    let head_str = std::str::from_utf8(&http[..head_end]).map_err(|_| "non-UTF8 HTTP headers")?;
    let mut content_length: Option<usize> = None;
    for line in head_str.split("\r\n").skip(1) {
        let (name, val) = line.split_once(": ").ok_or("malformed HTTP header line (expected ': ')")?;
        if name.is_empty()
            || !name.bytes().all(|b| {
                b.is_ascii_alphanumeric()
                    || matches!(b, b'!' | b'#' | b'$' | b'%' | b'&' | b'\'' | b'*' | b'+' | b'-' | b'.' | b'^' | b'_' | b'`' | b'|' | b'~')
            })
            || !val.bytes().all(|b| (32..=126).contains(&b))
        {
            return Err("non-canonical HTTP header line".into());
        }
        let lower = name.to_ascii_lowercase();
        if lower == "transfer-encoding" {
            return Err("Transfer-Encoding is not accepted by transparent lane-18 Content-Length extractor".into());
        }
        if lower == "content-length" {
            if content_length.is_some() {
                return Err("duplicate Content-Length header".into());
            }
            if val.is_empty()
                || val.len() > 7 // httpHeadProg bounds the prefix before each digit to < 1,000,000
                || !val.bytes().all(|b| b.is_ascii_digit())
                || (val.len() > 1 && val.starts_with('0'))
            {
                return Err("invalid canonical decimal Content-Length".into());
            }
            content_length = Some(val.parse::<usize>().map_err(|_| "invalid Content-Length")?);
        }
    }
    let body = &http[head_end + 4..];
    if content_length != Some(body.len()) {
        return Err("HTTP Content-Length does not match decrypted body length".into());
    }
    // jsonExtractProg accepts simple escapes only. An escaped backslash
    // followed by a literal 'u' still denotes two ordinary characters.
    let mut escaped = false;
    for &byte in body {
        if escaped && byte == b'u' {
            return Err("Unicode escapes are outside the public JSON reader".into());
        }
        escaped = !escaped && byte == b'\\';
    }
    use panzk_zktls::json::{JsonKind, JsonPathSegment, extract_json_path};
    let steps = path.iter().map(|p| match p {
        PathSeg::Key(key) => Ok(JsonPathSegment::Key(key)),
        PathSeg::Idx(i) => usize::try_from(*i).map(JsonPathSegment::Index).map_err(|_| "index out of range"),
    }).collect::<Result<Vec<_>, _>>()?;
    let selected = extract_json_path(body, &vec![false; body.len()], &steps)
        .map_err(|e| format!("invalid JSON selection: {e:?}"))?;
    // The VM hashes the original token, including both quotes of a string.
    let span = match selected.kind {
        JsonKind::String => selected.span.start - 1..selected.span.end + 1,
        _ => selected.span,
    };
    Ok(body[span].to_vec())
}

/// Keccak-256 1-block state output (21 words) for `label || fields` with optional `0x01` delimiter.
fn keccak1_state(label: &[u8], payload: &[u8], delimit: bool) -> ([u64; 21], [u64; 4]) {
    let mut blk = [0u8; 136];
    let n = label.len() + payload.len();
    assert!(n + usize::from(delimit) < 136, "single-block Keccak-256 overflow: {n}");
    blk[..label.len()].copy_from_slice(label);
    blk[label.len()..n].copy_from_slice(payload);
    if delimit {
        blk[n] = 0x01;
    }
    blk[135] |= 0x80;
    let mut st = [0u64; 25];
    for i in 0..17 {
        st[i] = u64::from_le_bytes(blk[8 * i..8 * i + 8].try_into().unwrap());
    }
    keccak_f(&mut st);
    let out21: [u64; 21] = st[..21].try_into().unwrap();
    let dg: [u64; 4] = st[..4].try_into().unwrap();
    (out21, dg)
}

/// Append one 11-cell Keccak-f output slot to `heap` (22 words: 21 output words + 0).
fn push_sponge_out(heap: &mut Vec<u64>, out21: &[u64; 21]) {
    heap.extend_from_slice(out21);
    heap.push(0);
}

/// Populate `treeProg` / `recordProg` / `leafProg`'s exact traversal sequence of 11-cell sponge outputs.
pub fn populate_resp_tree_outputs(heap: &mut Vec<u64>, records: &[Vec<u8>]) -> Result<[u64; 4], String> {
    fn chunk_tree(heap: &mut Vec<u64>, rec_idx: u32, hdr: &[u8; 5], ct: &[u8], tag: &[u8; 16], i: u32, n: u32) -> [u64; 4] {
        if n == 1 {
            if i == 0 {
                let mut payload = Vec::with_capacity(25);
                payload.extend_from_slice(&rec_idx.to_le_bytes());
                payload.extend_from_slice(hdr);
                payload.extend_from_slice(tag);
                let (out21, dg) = keccak1_state(b"pqtlsn/rhdr", &payload, true);
                push_sponge_out(heap, &out21);
                dg
            } else {
                let j = i - 1;
                let off = (j as usize) * 64;
                let chunk = &ct[off..(off + 64).min(ct.len())];
                let mut payload = Vec::with_capacity(8 + chunk.len() + 1);
                payload.extend_from_slice(&rec_idx.to_le_bytes());
                payload.extend_from_slice(&j.to_le_bytes());
                payload.extend_from_slice(chunk);
                payload.push(0x01);
                let (out21, dg) = keccak1_state(b"pqtlsn/chunk", &payload, false);
                push_sponge_out(heap, &out21);
                dg
            }
        } else {
            let cut = 1u32 << (31 - (n - 1).leading_zeros());
            let l = chunk_tree(heap, rec_idx, hdr, ct, tag, i, cut);
            let r = chunk_tree(heap, rec_idx, hdr, ct, tag, i + cut, n - cut);
            let mut payload = Vec::with_capacity(64);
            for w in l.into_iter().chain(r) {
                payload.extend_from_slice(&w.to_le_bytes());
            }
            let (out21, dg) = keccak1_state(b"pqtlsn/node", &payload, true);
            push_sponge_out(heap, &out21);
            dg
        }
    }

    fn rec_tree(heap: &mut Vec<u64>, records: &[Vec<u8>], i: u32, n: u32) -> Result<[u64; 4], String> {
        if n == 1 {
            let raw = &records[i as usize];
            if raw.len() < 22 {
                return Err("TLS record shorter than header + tag".into());
            }
            let hdr: [u8; 5] = raw[..5].try_into().unwrap();
            let ct = &raw[5..raw.len() - 16];
            let tag: [u8; 16] = raw[raw.len() - 16..].try_into().unwrap();
            let chunks = ct.len().div_ceil(64) as u32;
            Ok(chunk_tree(heap, i, &hdr, ct, &tag, 0, chunks + 1))
        } else {
            let cut = 1u32 << (31 - (n - 1).leading_zeros());
            let l = rec_tree(heap, records, i, cut)?;
            let r = rec_tree(heap, records, i + cut, n - cut)?;
            let mut payload = Vec::with_capacity(64);
            for w in l.into_iter().chain(r) {
                payload.extend_from_slice(&w.to_le_bytes());
            }
            let (out21, dg) = keccak1_state(b"pqtlsn/node", &payload, true);
            push_sponge_out(heap, &out21);
            Ok(dg)
        }
    }

    if records.is_empty() || records.len() > usize::from(u16::MAX) {
        return Err("response requires 1..=65535 records".into());
    }
    rec_tree(heap, records, 0, records.len() as u32)
}

/// A public-request `Move::Fulfil` leg proved under `AgentFulfilBook` (`shapes[1]`).
#[derive(Clone, Debug)]
pub struct AgentFulfilLeg {
    pub terms: Terms,
    pub before: Agent,
    pub witness: PublicFulfilWitness,
    pub salt: Root,
}

impl AgentFulfilLeg {
    pub fn new(terms: Terms, before: Agent, witness: PublicFulfilWitness, salt: Root) -> Self {
        Self { terms, before, witness, salt }
    }

    /// Prepare the post-state from the response and statement. Signature verification
    /// happens in the quorum subprogram during `run`.
    pub fn step_outcome(&self, me: &Root) -> Result<(Agent, i128, usize, Due, Vec<u8>), String> {
        let w = &self.witness;
        if w.call.request_has_secret {
            return Err("private-header / CATS_0 call refused on transparent lane 18".into());
        }
        if w.keeper == *me {
            return Err("an agent cannot be its own Move::Fulfil keeper".into());
        }
        let req_digest = w.call.digest()?;
        let expected_ctx = call::context(&wide(me), &w.ask, &req_digest, &wide(&w.keeper));
        w.call.notary.check(&w.statement, expected_ctx)?;
        let st = tls::read_shared_statement(&w.statement).map_err(|e| format!("{e:?}"))?;
        let Release::Relayed { resp_commit } = st.release else {
            return Err("expected a relayed response".into());
        };
        if wc::secret_commitment(Direction::Response, &w.sats) != st.core.sats_commit
            || tls::response_commitment(&st.core.sid, &w.response_records)
                .map_err(|e| format!("response commitment: {e:?}"))? != resp_commit
        {
            return Err("response records or SATS_0 do not match the signed statement".into());
        }
        let due_idx = self
            .before
            .dues
            .iter()
            .position(|d| d.to == req_digest && d.way == Way::Call(w.ask))
            .ok_or("no pending Way::Call due matches this PublicCall and Ask")?;
        if self.before.inbox.len() as u64 >= self.terms.room {
            return Err("agent inbox is full".into());
        }
        let opened = tls::open_stream(&w.sats, &w.response_records)
            .map_err(|e| format!("failed to open response TLS records under SATS_0: {e:?}"))?;
        if !opened.close_notify { return Err("missing server close_notify".into()); }
        let value = extract_http_json_value(&opened.plaintext, &w.call.path)?;
        let mut after = self.before.clone();
        let due = after.dues.remove(due_idx);
        let fee = self.terms.least.min(due.lamports);
        let mut words = answer_words(&value);
        words.truncate(usize::try_from(self.terms.words).unwrap_or(usize::MAX));
        after.inbox.push(Letter { sender: due.to, words, fee });
        let gain = -i128::from(due.lamports - fee);
        Ok((after, gain, due_idx, due, value))
    }

    /// Build the arena (ZERO `CATS_0`!) and execute `AgentFulfilBook` at `place`.
    pub fn run(&self, place: &Place) -> Result<(SemExecution, Agent, i128, Vec<u8>), String> {
        let (after, gain, due_idx, due, value) = self.step_outcome(&place.key)?;
        let w = &self.witness;
        let expected_tx = chain(&[h(self.salt, [0; 4]), place.key, w.keeper]);
        if place.tx != expected_tx {
            return Err("place.tx does not bind [salt, me, keeper] for Move::Fulfil".into());
        }

        let mut heap = vec![0u64; 2 * C_FREE];
        let write_blocks = |heap: &mut Vec<u64>, cell: usize, blocks: &[Root]| {
            heap[2 * cell..2 * cell + 4 * blocks.len()].copy_from_slice(blocks.as_flattened());
        };
        let push_aligned = |heap: &mut Vec<u64>, words: &[u64]| -> u64 {
            heap.resize(heap.len().next_multiple_of(4), 0);
            let at = (heap.len() / 2) as u64;
            heap.extend_from_slice(words);
            at
        };

        // Fixed header cells
        let t_root = self.terms.root();
        let before_root = self.before.root();
        let after_root = after.root();
        write_blocks(&mut heap, C_TERMS, &self.terms.blocks());
        write_blocks(&mut heap, C_TX, &[place.tx]);
        write_blocks(&mut heap, C_AT, &[[place.nonce, place.slot, 9, gain as i64 as u64]]);
        write_blocks(&mut heap, C_ME, &[place.key]);
        write_blocks(&mut heap, C_INST, &[place.inst]);
        write_blocks(&mut heap, C_OLD, &self.before.blocks());
        write_blocks(&mut heap, C_NEW, &after.blocks());
        write_blocks(&mut heap, C_X, &due.blocks());
        write_blocks(&mut heap, C_SALT, &[self.salt]);
        write_blocks(&mut heap, C_KEEPER, &[w.keeper]);
        write_blocks(&mut heap, C_CALL, &w.call.blocks()?);

        // Answer words digest
        let mut ans_words = answer_words(&value);
        ans_words.truncate(usize::try_from(self.terms.words).unwrap_or(usize::MAX));
        let words_dg_val = of_words(&ans_words);
        write_blocks(&mut heap, C_WORDS_DG, &[words_dg_val]);

        // Dues list
        let dues_dgs: Vec<Root> = self.before.dues.iter().map(Due::dg).collect();
        let dues_ptr = push_aligned(&mut heap, dues_dgs.as_flattened());
        write_blocks(&mut heap, C_ARG, &[[dues_ptr, self.before.dues.len() as u64, due_idx as u64, 0]]);

        // Path segments (3 cells = 6 words per segment)
        let mut path_words = Vec::with_capacity(6 * w.call.path.len());
        for seg in &w.call.path {
            let (tag_w, param, key_w) = encode_path_seg(seg)?;
            path_words.extend_from_slice(&[tag_w, param]);
            path_words.extend_from_slice(&key_w);
        }
        let path_ptr = push_aligned(&mut heap, &path_words);

        // Response-only RecordBook sub-arena at even cell `rec_base` (ZERO CATS_0!)
        heap.resize(heap.len().next_multiple_of(4), 0);
        let rec_base = (heap.len() / 2) as u64;
        let (rec_arena, resp_adv_local) = wc::response_only_arena(CallSide {
            secret: &w.sats,
            records: &w.response_records,
        })
        .map_err(|e| format!("response-only RecordBook arena: {e:?}"))?;
        heap.extend_from_slice(&rec_arena);

        // Quorum sub-arena at even cell `quorum_base`
        heap.resize(heap.len().next_multiple_of(4), 0);
        let quorum_base = (heap.len() / 2) as u64;
        let q_arena = quorum::arena(&w.call.notary.pins, &w.statement, &w.signatures)
            .ok_or("invalid pqtlsn quorum witness")?;
        heap.extend_from_slice(&q_arena);

        // pqtlsn response Merkle tree sponge outputs at `tree_out_base`
        heap.resize(heap.len().next_multiple_of(4), 0);
        let tree_out_base = (heap.len() / 2) as u64;
        let merkle_root = populate_resp_tree_outputs(&mut heap, &w.response_records)?;

        write_blocks(
            &mut heap,
            C_FULFIL,
            &[[quorum_base, rec_base, w.response_records.len() as u64, tree_out_base]],
        );
        write_blocks(&mut heap, C_JSON_ARG, &[[path_ptr, value.len() as u64, resp_adv_local, 0]]);

        // Populate `cCtxBuf` (34 words) and `cCtxOut` (2 × 11 cells)
        let req_dg = w.call.digest()?;
        let mut preimage = Vec::with_capacity(272);
        preimage.extend_from_slice(b"solana-squared.agent-call/v1");
        preimage.extend_from_slice(&wide(&place.key));
        preimage.extend_from_slice(&w.ask.episode.to_le_bytes());
        preimage.extend_from_slice(&w.ask.place.to_le_bytes());
        preimage.extend_from_slice(&req_dg);
        preimage.extend_from_slice(&wide(&w.keeper));
        assert_eq!(preimage.len(), 194);
        preimage.push(0x01);
        preimage.resize(272, 0);
        preimage[271] |= 0x80;
        let mut ctx_words = [0u64; 34];
        for i in 0..34 {
            ctx_words[i] = u64::from_le_bytes(preimage[8 * i..8 * i + 8].try_into().unwrap());
        }
        heap[2 * C_CTX_BUF..2 * C_CTX_BUF + 34].copy_from_slice(&ctx_words);
        let mut st = [0u64; 25];
        for blk in 0..2 {
            for j in 0..17 {
                st[j] ^= ctx_words[17 * blk + j];
            }
            keccak_f(&mut st);
            heap[2 * (C_CTX_OUT + 11 * blk)..2 * (C_CTX_OUT + 11 * blk) + 21].copy_from_slice(&st[..21]);
        }

        // Populate `cSatsOut` (11 cells) and `cRespOut` (11 cells)
        let (sats_out, _) = keccak1_state(b"pqtlsn/sats", &w.sats, true);
        heap[2 * C_SATS_OUT..2 * C_SATS_OUT + 21].copy_from_slice(&sats_out);

        let parsed = tls::read_shared_statement(&w.statement).map_err(|e| format!("{e:?}"))?;
        let mut resp_payload = Vec::with_capacity(68);
        resp_payload.extend_from_slice(&parsed.core.sid);
        resp_payload.extend_from_slice(&(w.response_records.len() as u32).to_le_bytes());
        for word in merkle_root {
            resp_payload.extend_from_slice(&word.to_le_bytes());
        }
        let (resp_out, _) = keccak1_state(b"pqtlsn/resp/v1", &resp_payload, true);
        heap[2 * C_RESP_OUT..2 * C_RESP_OUT + 21].copy_from_slice(&resp_out);

        heap.resize(heap.len().next_multiple_of(4), 0);

        let exec = book()
            .execute_with_args(0, 0, 0, &t_root, FUEL, before_root, heap)
            .map_err(|e| format!("AgentFulfilBook execution error: {e:?}"))?;
        let mut outs = vec![9, gain as i64 as u64, 0];
        outs.extend(place.outs());
        if exec.statement.outcome != SemOutcome::Ok
            || exec.statement.settled_root != after_root
            || exec.statement.outs != outs
        {
            return Err(format!(
                "AgentFulfilBook refused fulfilment: outcome={:?}, settled_eq={}, outs_eq={}",
                exec.statement.outcome,
                exec.statement.settled_root == after_root,
                exec.statement.outs == outs
            ));
        }
        Ok((exec, after, gain, value))
    }

    /// Prove this public-request `Move::Fulfil` under `key` (whose `shapes` include `shape.digest()`,
    /// e.g. `shapes[1]` alongside `SovereignBook` `shapes[0]`) for `ClosingBook` lane 18.
    pub fn prove_with_key(
        &self,
        inst: &Root,
        claim: &Claim,
        key: ProvenKey,
        shape: Descriptor,
        room: &SemTileCounts,
        entropy: [u8; 32],
    ) -> Result<ProvenLeg, String> {
        let place = Place::of(inst, claim).ok_or("claim is not a leg")?;
        if key.terms != self.terms.root() || key.asset != 0 || !key.shapes.contains(&shape.digest()) {
            return Err("ProvenKey does not match this agent's terms and AgentFulfilBook shape".into());
        }
        if !matches!(claim, Claim::Leg { vk, before, .. } if *vk == key.bound_vk() && *before == self.before.root()) {
            return Err("claim does not match this agent's bound_vk and pre-state".into());
        }
        let (exec, after, gain, _) = self.run(&place)?;
        if !matches!(claim, Claim::Leg { commitment, moves, .. }
            if *commitment == after.root() && i128::from(moves.lamports) == gain
                && moves.asset == 0 && moves.amount == 0)
        {
            return Err("claim does not match the fulfilment post-state and payout".into());
        }
        let counts = SemTileCounts::of(&exec);
        if !counts.fits(room) {
            return Err(format!("AgentFulfilBook run exceeds room: {counts:?}"));
        }
        let proof = LastWireProof::of(book(), exec, OPENING, room, entropy)
            .map_err(|e| format!("LastWireProof failed: {e:?}"))?;
        Ok(ProvenLeg { key, shape, proof })
    }
}

/// Opening shape used for `AgentFulfilBook` proofs inside `ClosingBook` lane 18.
/// Keep the batch opening rate and use the closing proof's 24-bit grinding
/// budget. The Common128 policy then fits the agent beside a small batch.
pub const OPENING: LastOpening = LastOpening::paths(crate::sem_vm::TableOpening {
    grinding: 24,
    ..LastOpening::ROOM.shape
});

/// Dues and path lengths exercised by the reference proof.
pub const ROOM_DUES: usize = 8;
pub const ROOM_PATH: usize = MAX_PATH;

/// Build a deterministic public-request 2-of-3 `pqtlsn` ML-DSA-87 quorum fixture (ZERO `CATS_0`!).
pub fn synthetic_public_witness(
    me: &Root,
    keeper: Root,
    ask: Ask,
    http_response: &[u8],
    path: Vec<PathSeg>,
    resp_chunks: &[usize],
) -> Result<(PublicFulfilWitness, Vec<u8>), String> {
    use panzk_zktls::aead::chacha20_poly1305_encrypt;
    use panzk_zktls::key_schedule::{record_nonce, traffic_key_and_iv};
    use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::statement::{
        Core, Release, Shared, Statement,
    };
    use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::template::{Template, encode_list};
    use panzk_zktls::pqtlsn_receipt::seat_key_digest;

    let keys: Vec<_> = (21u8..24).map(|b| tls::seat_key_pair(&[b; 32])).collect();
    let pins: Vec<_> = keys.iter().map(|(pk, _)| seat_key_digest(pk)).collect();

    // Public-only HTTP GET template: private ranges MUST be empty!
    let req_bytes = b"GET /api/v3/simple/price?ids=solana&vs_currencies=usd HTTP/1.1\r\nHost: api.coingecko.com\r\nAccept: application/json\r\nConnection: close\r\n\r\n";
    let tmpl = Template { text: req_bytes.to_vec(), private: vec![] };
    let tmpl_bytes = encode_list(&[tmpl]);
    let tmpl_digest = pqtlsn_wire::template::list_digest(&PqtlsnKeccak, &tmpl_bytes)
        .ok_or("failed to hash public request template")?;

    let server_id = [0x42u8; 32];
    let group: u16 = 0x11ec;
    let notary = Notary {
        pins: pins.clone(),
        threshold: 2,
        server_id,
        group,
        template: tmpl_digest,
    };
    let pub_call = PublicCall::new(notary, &tmpl_bytes, path)?;
    assert!(!pub_call.request_has_secret);

    let sats = [0x5au8; 32];
    let (rk, riv) = traffic_key_and_iv(&sats);
    let mut response_records = Vec::new();
    let mut off = 0usize;
    let mut seq = 0u64;
    for &sz in resp_chunks {
        if off >= http_response.len() {
            break;
        }
        let end = (off + sz).min(http_response.len());
        let mut inner = http_response[off..end].to_vec();
        inner.push(23u8); // application_data
        let total_len = (inner.len() + 16) as u16;
        let hdr = [23u8, 3, 3, (total_len >> 8) as u8, total_len as u8];
        let (ct, tag) = chacha20_poly1305_encrypt(&rk, &record_nonce(&riv, seq), &hdr, &inner);
        response_records.push([&hdr[..], &ct[..], &tag[..]].concat());
        off = end;
        seq += 1;
    }
    if off < http_response.len() {
        let mut inner = http_response[off..].to_vec();
        inner.push(23u8);
        let total_len = (inner.len() + 16) as u16;
        let hdr = [23u8, 3, 3, (total_len >> 8) as u8, total_len as u8];
        let (ct, tag) = chacha20_poly1305_encrypt(&rk, &record_nonce(&riv, seq), &hdr, &inner);
        response_records.push([&hdr[..], &ct[..], &tag[..]].concat());
        seq += 1;
    }
    // close_notify alert (content_type = 21)
    let close_inner = [1u8, 0u8, 21u8];
    let close_len = (close_inner.len() + 16) as u16;
    let close_hdr = [23u8, 3, 3, (close_len >> 8) as u8, close_len as u8];
    let (close_ct, close_tag) =
        chacha20_poly1305_encrypt(&rk, &record_nonce(&riv, seq), &close_hdr, &close_inner);
    response_records.push([&close_hdr[..], &close_ct[..], &close_tag[..]].concat());

    let sid = [0x71u8; 32];
    let req_digest = pub_call.digest()?;
    let ctx = call::context(&wide(me), &ask, &req_digest, &wide(&keeper));
    let core = Core {
        sid,
        context: ctx,
        time_unix: 1_766_800_000,
        group,
        suite: SUITE_CHACHA20_POLY1305_SHA256,
        server_id,
        template: tmpl_digest,
        cats_commit: [0x11u8; 32], // never opened on transparent lane 18!
        sats_commit: wc::secret_commitment(Direction::Response, &sats),
        req_commit: [0x22u8; 32], // public request already authenticated by template!
        seat_keys: tls::seat_pins_digest(&pins),
        share_root: [0x33; 32],
    };
    let shared = Shared {
        core,
        engine: ENGINE_AUTHENTICATED,
        binding: 3,
        split: 0,
        transcript_id: [0x34; 32],
        seats: 3,
        threshold: 2,
        release: Release::Relayed {
            resp_commit: tls::response_commitment(&sid, &response_records)
                .map_err(|e| format!("response commitment: {e:?}"))?,
        },
    };
    let signed = Statement::Shared(shared).to_bytes();
    assert_eq!(signed.as_bytes().len(), SHARED_LEN);
    let sigs = vec![
        tls::seat_sign(0, &keys[0].0, &keys[0].1, signed.as_bytes())
            .ok_or("seat 0 signing failed")?,
        tls::seat_sign(2, &keys[2].0, &keys[2].1, signed.as_bytes())
            .ok_or("seat 2 signing failed")?,
    ];
    let witness = PublicFulfilWitness {
        call: pub_call,
        ask,
        keeper,
        statement: signed.as_bytes().to_vec(),
        signatures: sigs,
        sats,
        response_records,
    };
    Ok((witness, tmpl_bytes))
}

/// Reference execution defining the fixed room for `verifier/agent-fulfil/verifier.desc`.
fn reference_execution() -> Result<SemExecution, String> {
    let me: Root = [0xa9e47, 1, 2, 3];
    let keeper: Root = [0x9ee9e2, 4, 5, 6];
    let inst: Root = [12, 13, 14, 15];
    let salt: Root = [99, 100, 101, 102];
    let ask = Ask { episode: 0, place: 0 };

    // A padded JSON response across three data records and close_notify
    // exercising multi-level object + array path extraction and multi-word answer hashing.
    let body = br#"{"meta":{"src":"coingecko","pad":"0123456789abcdef0123456789abcdef"},"assets":[{"sym":"btc","usd":99999},{"sym":"sol","quote":{"usd":{"a":{"b":{"c":{"d":"187.42000000000000"}}}},"vol":123456789}}]}"#;
    let http = format!(
        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nX-Cache: HIT\r\nContent-Length: {}\r\n\r\n{}",
        body.len(),
        std::str::from_utf8(body).unwrap()
    );
    let path = vec![
        PathSeg::Key(b"assets".to_vec()),
        PathSeg::Idx(1),
        PathSeg::Key(b"quote".to_vec()),
        PathSeg::Key(b"usd".to_vec()),
        PathSeg::Key(b"a".to_vec()),
        PathSeg::Key(b"b".to_vec()),
        PathSeg::Key(b"c".to_vec()),
        PathSeg::Key(b"d".to_vec()),
    ];
    debug_assert_eq!(path.len(), ROOM_PATH);
    let (witness, _) = synthetic_public_witness(&me, keeper, ask, http.as_bytes(), path, &[96, 96, 192])?;

    let terms = Terms {
        least: 5_000,
        reserve: 1_000_000,
        epoch_cap: 500_000,
        epoch_slots: 100,
        bounty: 10_000,
        room: 8,
        words: 16,
        lapse: 100,
        delay: 20,
        asset_caps: vec![],
        soon_vks: vec![],
        asks: None,
        beacon: super::Beacon { depth: 8, roots: vec![super::BeaconTree::new([71; 4], 8, 0).root()] },
    };
    let mut agent = Agent::new(super::Mind::Reflex(vec![]));
    agent.treasury = 5_000_000;
    for i in 0..ROOM_DUES {
        let to = if i == ROOM_DUES - 1 { witness.call.digest()? } else { wide(&[i as u64 + 10; 4]) };
        let way = if i == ROOM_DUES - 1 { Way::Call(ask) } else { Way::Here };
        agent.dues.push(Due { to, lamports: 50_000, way, last: 200 });
    }
    let tx = chain(&[h(salt, [0; 4]), me, keeper]);
    let place = Place { tx, nonce: 1, slot: 10, key: me, inst };
    let leg = AgentFulfilLeg::new(terms, agent, witness, salt);
    let (exec, _, _, _) = leg.run(&place)?;
    Ok(exec)
}

/// The verifier fits the reference trace. More records, longer values or
/// different agent state can exceed these tile counts even for shorter paths.
pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| {
        let mut n = SemTileCounts::of(&reference_execution().expect("reference AgentFulfilBook run"));
        // Quorum.signature gives SampleInBall 264 bytes. ballProg consumes
        // one per invocation, including rejected bytes. A different message
        // can therefore need more activations even for a shorter response.
        // The quorum sub-book starts at region 1 (ball 12, signature 16).
        const BALL: usize = 1 + 12;
        const SIGNATURE: usize = 1 + 16;
        n.activations[BALL] = 264 * n.activations[SIGNATURE];
        for x in n.activations.iter_mut() {
            *x = (*x).max(1);
        }
        n
    })
}

/// Shape files recorded by `record_shapes agent-fulfil` for `panzk-verifier-emit`.
pub fn shape_files() -> Result<Vec<(&'static str, String)>, StepError> {
    let e = reference_execution().map_err(|_| StepError::Refused)?;
    Ok(LastWireProof::of(book(), e, OPENING, room(), [0; 32])?.files()?)
}

#[cfg(test)]
#[path = "fulfil_tests.rs"]
mod tests;
