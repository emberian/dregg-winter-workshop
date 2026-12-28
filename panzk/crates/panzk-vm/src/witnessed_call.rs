//! The record layer of a witnessed call, proved in `sem_vm`.
//!
//! One direction of a TLS 1.3 session (`TLS_CHACHA20_POLY1305_SHA256`) is opened inside a proof
//! by the Lean-authored book `witnessed_records.sembook` (Lean
//! `PanZk.WitnessedCall.RecordBook.recordBook`): from a hidden traffic secret the book derives
//! the record key and IV, opens every record with its Poly1305 tag checked, splits each inner
//! plaintext, follows `KeyUpdate`s, ends at `close_notify`, and binds the application data byte
//! for byte to the plaintext stream cells the text regions read.
//!
//! What this module does: lay out the arena the book reads (the prover's side,
//! [`execute_direction`]) and compute the public values a verifier checks the statement against
//! ([`chain_digest`], [`secret_commitment`], [`settled_root`], [`check_statement`]). Rust builds
//! no constraint: it computes the advice the book checks (keys, content lengths and types) by the
//! reference functions of `panzk_zktls`.
//!
//! The composed book of one call ([`WITNESSED_CALL_SEMBOOK`], Lean `callBook`) runs both
//! directions and the request check against the call template's layout from one root
//! ([`execute_call`], [`check_call_statement`]). A run of calls folds their roots in one proof
//! ([`run`], `witnessed_run.sembook`).
//!
//! In this cut the record ciphertexts are public: the verifier holds them (it recomputes
//! pqtlsn's record commitment from them through pqtlsn's functions) and recomputes the chain
//! digest the book returns. A verifier therefore learns the records and their lengths, not the
//! secret, the keys or the plaintext.

use panzk_zktls::aead::chacha20_xor;
use panzk_zktls::key_schedule::{hkdf_expand_label, record_nonce, traffic_key_and_iv};
use panzk_zktls::pqtlsn_receipt::PqtlsnKeccak;
use panzk_zktls::pqtlsn_receipt::pqtlsn_wire::digest::{cats_commitment, sats_commitment};

use crate::sem_vm::{HashSpongeKind, SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement};
use crate::witnessed_response::{JsonReveal, JsonRevealSpec, PathSeg, ResponseReveal, Revealed, json_escape, value_commitment};

pub mod run;
pub mod notarized;

/// The book (Lean `PanZk.WitnessedCall.RecordBook.recordBook`, `panzk-zkvm-emit
/// witnessed-call-artifacts`).
pub const WITNESSED_RECORDS_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/witnessed_records.sembook");

/// The fuel a root call is given.
pub const FUEL: u64 = 1 << 40;

/// The cell holding the root advice (`arg0` of the root call): cells below it are the text
/// regions' byte-automaton table (`witnessed_text`).
pub const ROOT_ADVICE: u64 = 4096;

/// Which direction of the session a root call opens (`arg1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Direction {
    /// The server's records, under `server_application_traffic_secret_0`.
    Response = 0,
    /// The client's records, under the client application traffic secret.
    Request = 1,
}

/// A run of the book on one direction, with what the prover keeps.
pub struct DirectionRun {
    pub execution: SemExecution,
    /// The direction's application data (the stream the book bound).
    pub stream: Vec<u8>,
    /// The stream's first cell in the arena.
    pub stream_base: u64,
}

fn le_word(b: &[u8]) -> u64 {
    let mut w = [0u8; 8];
    w[..b.len()].copy_from_slice(b);
    u64::from_le_bytes(w)
}

fn words4(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| le_word(&b[8 * i..8 * i + 8]))
}

fn split_record(rec: &[u8]) -> Result<(&[u8], &[u8], &[u8]), SemVmError> {
    if rec.len() < 5 + 16 + 1 || rec.len() >= 5 + (1 << 16) {
        return Err(SemVmError::Execution("a record is shorter than a header, a type byte and a tag".into()));
    }
    let (hdr, body) = rec.split_at(5);
    let (ct, tag) = body.split_at(body.len() - 16);
    Ok((hdr, ct, tag))
}

/// The ciphertext cells of a record: 16 bytes a cell, zero past the ciphertext, padded with zero
/// cells to a multiple of four.
fn ct_cells(ct: &[u8]) -> Vec<[u64; 2]> {
    let chunks = ct.len().div_ceil(64);
    (0..4 * chunks)
        .map(|c| {
            let at = |o: usize| le_word(ct.get(16 * c + o..(16 * c + o + 8).min(ct.len())).unwrap_or(&[]));
            [at(0), at(8)]
        })
        .collect()
}

/// The book's sponge (`hashKind := .turboShake12`): one-block `Keccak-p[1600, 12]`.
const SPONGE: HashSpongeKind = HashSpongeKind::TurboShake12;

/// The chain digest the book computes over a direction's record area: per 64-byte chunk two
/// one-block sponge hashes of the digest and two ciphertext cells, then per record one of the
/// digest, the header word, the ciphertext length and the tag.
pub fn chain_digest(records: &[Vec<u8>]) -> Result<[u64; 4], SemVmError> {
    let h = SPONGE;
    let mut d = [0u64; 4];
    for rec in records {
        let (hdr, ct, tag) = split_record(rec)?;
        let cells = ct_cells(ct);
        for pair in cells.chunks_exact(2) {
            d = h.hash64([d[0], d[1], d[2], d[3], pair[0][0], pair[0][1], pair[1][0], pair[1][1]]);
        }
        d = h.hash64([d[0], d[1], d[2], d[3], le_word(hdr), ct.len() as u64, le_word(&tag[..8]), le_word(&tag[8..])]);
    }
    Ok(d)
}

/// The commitment the notary's statement carries for the direction's secret, by pqtlsn's own
/// functions: `sats_commit` (`Keccak-256("pqtlsn/sats" ‖ SATS_0)`) for the response,
/// `cats_commit` for the request.
pub fn secret_commitment(dir: Direction, secret: &[u8; 32]) -> [u8; 32] {
    match dir {
        Direction::Response => sats_commitment(&PqtlsnKeccak, secret),
        Direction::Request => cats_commitment(&PqtlsnKeccak, secret),
    }
}

/// The statement's `settled_root`: the book sponge's one-block hash of the commitment's words and
/// the chain digest.
pub fn settled_root(commitment: &[u8; 32], digest: &[u64; 4]) -> [u64; 4] {
    let c = words4(commitment);
    SPONGE.hash64([c[0], c[1], c[2], c[3], digest[0], digest[1], digest[2], digest[3]])
}

/// What a verifier checks of the statement, beside the proof: the root call opened the direction
/// `dir` from the root advice cell, ended `Ok`, and settled the root of `commitment` and the
/// records' chain digest.
pub fn check_statement(stmt: &SemVmStatement, dir: Direction, commitment: &[u8; 32], records: &[Vec<u8>]) -> Result<(), SemVmError> {
    let want = settled_root(commitment, &chain_digest(records)?);
    if stmt.entry_region != 0
        || stmt.arg0 != ROOT_ADVICE
        || stmt.arg1 != dir as u64
        || stmt.fuel_limit != FUEL
        || stmt.pre_root != [0; 4]
        || stmt.outcome != SemOutcome::Ok
        || stmt.settled_root != want
    {
        return Err(SemVmError::InvalidStatement("not the witnessed-records statement of these records".into()));
    }
    Ok(())
}

/// The book, loaded.
pub fn records_program() -> Result<SemVmProgram, SemVmError> {
    SemVmProgram::from_lean_book_bytes(WITNESSED_RECORDS_SEMBOOK)
}

/// The arena a book reads, two words a cell.
pub(crate) struct Arena(pub(crate) Vec<u64>);

impl Arena {
    /// The arena of the call book (and of the run book over it): the string automaton's table
    /// (the book's first region named `str_table`, Lean `callTextIds.table`) at cell 0, the
    /// response automaton's (its second, `callStreamIds.table2`) at cell 4096, zero cells up to
    /// [`CALL_ADVICE`]. `call_root` anchors them there (Lean `callRootSrc`).
    pub(crate) fn with_tables(prog: &SemVmProgram) -> Result<Self, SemVmError> {
        let mut ar = Arena(vec![0; 2 * CALL_ADVICE as usize]);
        for (k, base) in [(0, crate::witnessed_text::TABLE_CELL), (1, crate::witnessed_text::RESPONSE_TABLE2_CELL)] {
            let region = region_id(prog, "str_table", k)?;
            for (v, next) in crate::witnessed_response::table_rows(prog, region)?.iter().enumerate() {
                ar.0[2 * (base as usize + v)] = *next;
            }
        }
        Ok(ar)
    }
    pub(crate) fn cell(&mut self, a: u64, b: u64) -> u64 {
        let c = (self.0.len() / 2) as u64;
        self.0.extend([a, b]);
        c
    }
    pub(crate) fn set(&mut self, c: u64, a: u64, b: u64) {
        self.0[2 * c as usize] = a;
        self.0[2 * c as usize + 1] = b;
    }
}

fn iv_words(iv: &[u8; 12]) -> (u64, u64) {
    (le_word(&iv[..4]), le_word(&iv[4..]))
}

fn next_secret(secret: &[u8; 32]) -> [u8; 32] {
    hkdf_expand_label(secret, b"traffic upd", b"", 32)
}

/// Append one direction's area to the arena: its root advice (`dir_root`'s eleven cells), the
/// records, a zero cell, the per-record advice and the stream. Returns the root advice cell, the
/// direction's application data and its stream base.
fn append_direction(ar: &mut Arena, secret: &[u8; 32], records: &[Vec<u8>]) -> Result<(u64, Vec<u8>, u64), SemVmError> {
    let root = ar.cell(0, 0);
    for _ in 1..11 {
        ar.cell(0, 0);
    }
    // The records, with the per-record advice beside them.
    let mut adv: Vec<[u64; 2]> = Vec::new();
    let mut cur = *secret;
    let (mut key, mut iv) = traffic_key_and_iv(&cur);
    let mut seq = 0u64;
    let mut stream = Vec::new();
    let rec_ptr = (ar.0.len() / 2) as u64;
    for rec in records {
        let (hdr, ct, tag) = split_record(rec)?;
        ar.cell(le_word(hdr), ct.len() as u64);
        for c in ct_cells(ct) {
            ar.cell(c[0], c[1]);
        }
        ar.cell(le_word(&tag[..8]), le_word(&tag[8..]));
        let inner = chacha20_xor(&key, 1, &record_nonce(&iv, seq), ct);
        let l = inner.iter().rposition(|&b| b != 0).ok_or_else(|| SemVmError::Execution("an all-zero inner plaintext".into()))?;
        let typ = inner[l];
        let mut cells = [[l as u64, typ as u64], [0; 2], [0; 2], [0; 2], [0; 2], [0; 2]];
        seq += 1;
        match (typ, &inner[..l]) {
            (23, c) => stream.extend_from_slice(c),
            (22, [24, 0, 0, 1, 0 | 1]) => {
                cur = next_secret(&cur);
                (key, iv) = traffic_key_and_iv(&cur);
                seq = 0;
                let k = words4(&key);
                let (ivl, ivh) = iv_words(&iv);
                let n = words4(&next_secret(&cur));
                cells[1..].copy_from_slice(&[[k[0], k[1]], [k[2], k[3]], [ivl, ivh], [n[0], n[1]], [n[2], n[3]]]);
            }
            _ => {}
        }
        adv.extend(cells);
    }
    // A zero header cell after the last record: where a direction that need not end with
    // `close_notify` (the request) ends.
    ar.cell(0, 0);
    let adv_ptr = (ar.0.len() / 2) as u64;
    for c in &adv {
        ar.cell(c[0], c[1]);
    }
    let stream_base = (ar.0.len() / 2) as u64;
    for c in stream.chunks(16) {
        let mut b = [0u8; 16];
        b[..c.len()].copy_from_slice(c);
        ar.cell(le_word(&b[..8]), le_word(&b[8..]));
    }
    // Two zero cells after the stream: the response check reads a few bytes past it.
    ar.cell(0, 0);
    ar.cell(0, 0);
    // The root advice.
    let s = words4(secret);
    let (k0, iv0) = traffic_key_and_iv(secret);
    let k = words4(&k0);
    let (ivl, ivh) = iv_words(&iv0);
    let n = words4(&next_secret(secret));
    let d = chain_digest(records)?;
    let rows = [
        [s[0], s[1]], [s[2], s[3]], [k[0], k[1]], [k[2], k[3]], [ivl, ivh], [n[0], n[1]], [n[2], n[3]],
        [rec_ptr, stream_base], [stream.len() as u64, adv_ptr], [d[0], d[1]], [d[2], d[3]],
    ];
    for (i, r) in rows.iter().enumerate() {
        ar.set(root + i as u64, r[0], r[1]);
    }
    Ok((root, stream, stream_base))
}

/// Lay out the arena for one direction and run the book on it natively. `secret` is the
/// direction's first application traffic secret, `records` its protected records in order (for
/// the response the last is the server's `close_notify`; the request may end without one).
pub fn execute_direction(prog: &SemVmProgram, dir: Direction, secret: &[u8; 32], records: &[Vec<u8>]) -> Result<DirectionRun, SemVmError> {
    let mut ar = Arena(vec![0; 2 * ROOT_ADVICE as usize]);
    let (root, stream, stream_base) = append_direction(&mut ar, secret, records)?;
    debug_assert_eq!(root, ROOT_ADVICE);
    let execution = prog.execute(0, ROOT_ADVICE, dir as u64, FUEL, [0; 4], ar.0)?;
    Ok(DirectionRun { execution, stream, stream_base })
}

/// Lay out a compact response-only `RecordBook` sub-arena (`SATS_0` + server response records,
/// ZERO `CATS_0` and ZERO request records) for relocation inside `AgentFulfilBook` (`FpPcsLink.relocate`).
/// Returns `(arena_words, resp_root_advice_local_cell)`.
pub fn response_only_arena(resp: CallSide<'_>) -> Result<(Vec<u64>, u64), SemVmError> {
    let mut ar = Arena(vec![0; 4]); // local cells 0..2 reserved (null sentinel); root = 2
    let (root, _, _) = append_direction(&mut ar, resp.secret, resp.records)?;
    Ok((ar.0, root))
}

/// The composed book of one witnessed call (Lean `PanZk.WitnessedCall.RecordBook.callBook`): both
/// directions' record regions, the request check, the event-stream response check (regions 14 ..
/// 42), `call_body` (region 43) and the response shapes (`shape_model` 44, `shape_json` 45 and
/// `shape_json_cl` 46 with their checks `resp_check_json`, `resp_check_json_cl`, `resp_body_json`,
/// `http_hdr_cl`, `dec_run`), entry `call_root`, which makes the call's row-0 calls (the two
/// automata's tables) and returns what `call_body` returns on its advice.
pub const WITNESSED_CALL_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/sem_vm/witnessed_call.sembook");

/// The id of the `k`-th region (in id order) named `name` in the loaded book: region ids are
/// read from the emitted book, never copied from Lean by hand.
pub fn region_id(prog: &SemVmProgram, name: &str, k: usize) -> Result<u64, SemVmError> {
    prog.regions()
        .iter()
        .filter(|r| r.name == name)
        .nth(k)
        .map(|r| r.region_id)
        .ok_or_else(|| SemVmError::InvalidProgram(format!("the book has no region {name} number {k}")))
}

/// The cell of the call advice (`call_root`'s `arg0`), past the two tables.
pub const CALL_ADVICE: u64 = 8192;

/// The reveals the call book checks of a model API's response, in its order (Lean
/// `callStreamIds`): the model of the `message_start` event and the stop reason of the
/// `message_delta` event, shown, and the text of the deltas, committed under `text_salt`.
pub fn call_reveals(text_salt: [u8; 32]) -> Vec<ResponseReveal<'static>> {
    vec![
        ResponseReveal::First(vec![b"message", b"model"]),
        ResponseReveal::First(vec![b"delta", b"stop_reason"]),
        ResponseReveal::Text(vec![b"delta", b"text"], text_salt),
    ]
}

/// What a verifier is told of a model API's response: the shown model and stop reason (their
/// canonical serializations) and the commitment of the answer's text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallReveals {
    pub model: Vec<u8>,
    pub stop: Vec<u8>,
    pub text_commitment: [u8; 32],
}

impl CallReveals {
    fn of(revealed: &[Revealed]) -> Result<Self, SemVmError> {
        match revealed {
            [Revealed::Shown(model), Revealed::Shown(stop), Revealed::Committed { commitment, .. }] => {
                Ok(CallReveals { model: model.clone(), stop: stop.clone(), text_commitment: *commitment })
            }
            _ => Err(SemVmError::InvalidProgram("the call's reveals are two shown values and a committed text".into())),
        }
    }
}

/// How the prover reads a call's response: the shape region `call_body` runs (Lean `shape_model`;
/// `shape_json` or `shape_json_cl`, as the response frames its body).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResponseKind {
    /// A model API's streamed messages response, its answer's text committed under `text_salt`.
    ModelApi { text_salt: [u8; 32] },
    /// A response whose body is one JSON document (a tool's answer), with the reveals its template
    /// declares, in order.
    Json(Vec<JsonRevealSpec>),
}

/// **What a verifier holds of a call's response** (Lean `CallHolds.RespShape`): its shape and what
/// the shape reveals. The verifier gets the reveals from the prover and checks them against the
/// proof through the call's root ([`call_settled_root`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RespShape {
    /// A model API's event stream: the shown model and stop reason, the answer's commitment.
    ModelApi(CallReveals),
    /// One JSON document and its reveals, each at a declared path, shown or committed.
    Json(Vec<JsonReveal>),
}

fn hash_pair(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    SPONGE.hash64([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
}

/// The digest of a path (Lean `Resp.pathDigest Hr zeroSalt`): four zero words for the empty path,
/// `H(H(step) ‖ rest)` for a step and the rest, the step's eight words `[1, 0, 0, 0]` and the value
/// commitment of a key's escaped bytes under 32 zero bytes, or `[2, i, 0, 0, 0, 0, 0, 0]` for an
/// index.
pub fn path_digest(path: &[PathSeg]) -> [u64; 4] {
    match path.split_first() {
        None => [0; 4],
        Some((s, rest)) => {
            let step = match s {
                PathSeg::Key(k) => {
                    let w = words4(&value_commitment(&[0; 32], &json_escape(k)));
                    SPONGE.hash64([1, 0, 0, 0, w[0], w[1], w[2], w[3]])
                }
                PathSeg::Idx(i) => SPONGE.hash64([2, *i, 0, 0, 0, 0, 0, 0]),
            };
            hash_pair(step, path_digest(rest))
        }
    }
}

/// The chain of a JSON document's reveals (Lean `CallHolds.jsonRevChain`): four zero words for
/// none, `H(H(pathDigest ‖ c) ‖ rest)` for a reveal and the rest, `c` the commitment of the shown
/// value under 32 zero bytes or the committed value's commitment.
pub fn json_reveal_chain(reveals: &[JsonReveal]) -> [u64; 4] {
    reveals.iter().rev().fold([0; 4], |rest, r| {
        let (path, c) = match r {
            JsonReveal::Shown { path, value } => (path, value_commitment(&[0; 32], value)),
            JsonReveal::Committed { path, commitment } => (path, *commitment),
        };
        hash_pair(hash_pair(path_digest(path), words4(&c)), rest)
    })
}

impl RespShape {
    /// The shape's part of the call's root (Lean `RespShape.root`): for a model API
    /// `H(H(vModel ‖ vStop) ‖ c)`, `vModel` and `vStop` the value commitments of the shown model and
    /// stop reason under 32 zero bytes, `c` the answer's commitment; for a JSON document
    /// `H(0⁴ ‖ H([1, 0, 0, 0] ‖ R))`, `R` the chain of its reveals (Lean `jsonRootOf`,
    /// [`json_reveal_chain`]; four zero words for none).
    pub fn root(&self) -> [u64; 4] {
        let h = |a: [u64; 4], b: [u64; 4]| SPONGE.hash64([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]);
        match self {
            RespShape::ModelApi(r) => {
                let vm = words4(&crate::witnessed_response::value_commitment(&[0; 32], &r.model));
                let vs = words4(&crate::witnessed_response::value_commitment(&[0; 32], &r.stop));
                h(h(vm, vs), words4(&r.text_commitment))
            }
            RespShape::Json(revs) => h([0; 4], h([1, 0, 0, 0], json_reveal_chain(revs))),
        }
    }

    /// The hash records the call's response part allocates: the shape's root record; for a model
    /// API the commitments of the two shown values and of the answer's text; for a JSON document
    /// `json_reveals`' record once a reveal and once at the end, and for each reveal
    /// `path_digest`'s once a step and once at the end, one commitment a key and one of the value.
    pub fn allocations(&self) -> u64 {
        match self {
            RespShape::ModelApi(_) => 4,
            RespShape::Json(revs) => {
                2 + revs
                    .iter()
                    .map(|r| {
                        let path = match r {
                            JsonReveal::Shown { path, .. } | JsonReveal::Committed { path, .. } => path,
                        };
                        let keys = path.iter().filter(|s| matches!(s, PathSeg::Key(_))).count() as u64;
                        1 + path.len() as u64 + 1 + keys + 1
                    })
                    .sum::<u64>()
            }
        }
    }

    /// The model API's reveals, if the shape is one.
    pub fn model_api(&self) -> Option<&CallReveals> {
        match self {
            RespShape::ModelApi(r) => Some(r),
            RespShape::Json(_) => None,
        }
    }
}

/// The composed book, loaded.
pub fn call_program() -> Result<SemVmProgram, SemVmError> {
    SemVmProgram::from_lean_book_bytes(WITNESSED_CALL_SEMBOOK)
}

/// One direction of a call: its first application traffic secret and its records.
pub struct CallSide<'a> {
    pub secret: &'a [u8; 32],
    pub records: &'a [Vec<u8>],
}

/// A run of the composed book on one call, with each direction's application data and what the
/// response reveals.
pub struct CallRun {
    pub execution: SemExecution,
    pub request: Vec<u8>,
    pub response: Vec<u8>,
    pub shape: RespShape,
}

/// Lay out the composed book's arena and run it natively: the two tables ([`Arena::with_tables`]),
/// the call advice at [`CALL_ADVICE`], then [`append_call`]'s areas. `blocks` and `salts` are the
/// request layout (Lean `RequestRegions.layoutBlocks` of the call template, each run's salt,
/// `witnessed_text::append_layout`); `kind` how the response is read.
pub fn execute_call(
    prog: &SemVmProgram,
    request: CallSide<'_>,
    response: CallSide<'_>,
    blocks: &[[u64; 4]],
    salts: &[[u8; 32]],
    kind: ResponseKind,
) -> Result<CallRun, SemVmError> {
    let mut ar = Arena::with_tables(prog)?;
    let (call, request, response, shape) = append_call(&mut ar, prog, request, response, blocks, salts, kind)?;
    debug_assert_eq!(call, CALL_ADVICE);
    let execution = prog.execute(region_id(prog, "call_root", 0)?, call, 0, FUEL, [0; 4], ar.0)?;
    Ok(CallRun { execution, request, response, shape })
}

/// Append one call's area to the arena: its call advice (four cells: `(respAdv, reqAdv)`,
/// `(lay, ra)`, `(pub, zs)`, `(form, 0)`), the response and request directions, the request layout,
/// the response check's cells over the response direction's stream (a model API's:
/// [`crate::witnessed_response::append_response`]; a JSON document's:
/// [`crate::witnessed_response::append_response_json`]) and the zero salt of the shown values'
/// commitments. Returns the call advice cell (`call_body`'s `arg0`), the request's and the
/// response's application data, and the response's shape.
pub(crate) fn append_call(
    ar: &mut Arena,
    prog: &SemVmProgram,
    request: CallSide<'_>,
    response: CallSide<'_>,
    blocks: &[[u64; 4]],
    salts: &[[u8; 32]],
    kind: ResponseKind,
) -> Result<(u64, Vec<u8>, Vec<u8>, RespShape), SemVmError> {
    let call = ar.cell(0, 0);
    ar.cell(0, 0);
    ar.cell(0, 0);
    ar.cell(0, 0);
    let (resp_adv, resp_stream, resp_base) = append_direction(ar, response.secret, response.records)?;
    let (req_adv, req_stream, _) = append_direction(ar, request.secret, request.records)?;
    let lay = crate::witnessed_text::append_layout(&mut ar.0, prog.hash_kind(), blocks, salts)?;
    // the form word of the call advice's fourth cell: `call_body` runs `shape_model + form`
    let (part, shape, form) = match kind {
        ResponseKind::ModelApi { text_salt } => {
            let part = crate::witnessed_response::append_response(&mut ar.0, resp_base, &resp_stream, &call_reveals(text_salt))?;
            let reveals = CallReveals::of(&part.revealed)?;
            (part, RespShape::ModelApi(reveals), 0)
        }
        ResponseKind::Json(reveals) => {
            let (part, told) = crate::witnessed_response::append_response_json(&mut ar.0, resp_base, &resp_stream, &reveals)?;
            let form = if part.length_framed { 2 } else { 1 };
            (part, RespShape::Json(told), form)
        }
    };
    let zs = ar.cell(0, 0);
    ar.cell(0, 0);
    ar.cell(0, 0);
    ar.set(call, resp_adv, req_adv);
    ar.set(call + 1, lay, part.ra);
    ar.set(call + 2, part.pub_cell, zs);
    ar.set(call + 3, form, 0);
    Ok((call, req_stream, resp_stream, shape))
}

/// The composed book's settled root (Lean `CallHolds.callRootWords`, the root `CallCheck` has a
/// verifier recompute): `H(H(H(respRoot ‖ reqRoot) ‖ layoutDigest) ‖ shapeRoot)`, each direction's
/// root [`settled_root`] of its secret's commitment and its records' chain digest, the shape's root
/// [`RespShape::root`]. For a model API this is `H(H(H(respRoot ‖ reqRoot) ‖ layoutDigest) ‖
/// H(H(vModel ‖ vStop) ‖ c))` (Lean `callRootWords_modelApi`).
pub fn call_settled_root(
    request: (&[u8; 32], &[Vec<u8>]),
    response: (&[u8; 32], &[Vec<u8>]),
    blocks: &[[u64; 4]],
    shape: &RespShape,
) -> Result<[u64; 4], SemVmError> {
    let r = settled_root(response.0, &chain_digest(response.1)?);
    let q = settled_root(request.0, &chain_digest(request.1)?);
    let l = crate::witnessed_text::layout_digest(SPONGE, [0; 4], blocks);
    Ok(call_root(q, r, l, shape))
}

/// Same call root when the peer authenticates the two settled direction roots directly.
/// The ledger agent commits to the same response shape and call as the VM.
pub fn call_root(q: [u64; 4], r: [u64; 4], layout: [u64; 4], shape: &RespShape) -> [u64; 4] {
    hash_pair(hash_pair(hash_pair(r, q), layout), shape.root())
}

/// What a verifier checks of a call's statement beside the proof: the entry `call_root` on the
/// call advice ended `Ok` and settled the root of the statement's `cats_commit` and
/// `sats_commit` (`request.0`, `response.0`), the records it holds, the template's layout and the
/// response's shape with its reveals.
pub fn check_call_statement(
    prog: &SemVmProgram,
    stmt: &SemVmStatement,
    request: (&[u8; 32], &[Vec<u8>]),
    response: (&[u8; 32], &[Vec<u8>]),
    blocks: &[[u64; 4]],
    shape: &RespShape,
) -> Result<(), SemVmError> {
    let want = call_settled_root(request, response, blocks, shape)?;
    if stmt.entry_region != region_id(prog, "call_root", 0)?
        || stmt.arg0 != CALL_ADVICE
        || stmt.arg1 != 0
        || stmt.fuel_limit != FUEL
        || stmt.pre_root != [0; 4]
        || stmt.outcome != SemOutcome::Ok
        || stmt.settled_root != want
    {
        return Err(SemVmError::InvalidStatement("not the witnessed-call statement of these records and template".into()));
    }
    Ok(())
}
