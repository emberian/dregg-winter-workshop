//! A run of witnessed calls proved by one `sem_vm` book: `witnessed_run.sembook` (Lean
//! `PanZk.WitnessedCall.Run.runBook`, `panzk-zkvm-emit witnessed-call-artifacts`).
//!
//! The book is the call book's regions ([`super::WITNESSED_CALL_SEMBOOK`]: its entry `call_root`
//! `call_root`, the response check, the call itself `call_body`), then `run_step` and
//! the entry `run_root` (their ids read from the book by name, [`super::region_id`]). The entry makes the row-0 calls `call_root` makes for one
//! call (the two automata's tables), once for the run (a book run makes one row-0 call to a region
//! at most; Lean `row0Once`), then runs `call_body` once a call, in the order the calls are
//! listed, and returns the hash record of `foldRoots H g [r0, .., r(n-1)]`: from the run
//! identifier's four words `g`, one sponge hash of the accumulator and each call's root (Lean
//! `rootC`, `root_satisfies`, `step_satisfies`, `foldRoots_pins`). The statement's `arg1` is the
//! number of calls.
//!
//! What a verifier holds and checks beside the proof ([`RunEnvelope::statement`], [`check_chain`]):
//! each call's signed statement (under the seats it pins), its records and its template's layout,
//! and each call's response shape with its reveals (a model API's shown model and stop reason and
//! answer's commitment; nothing of a JSON document), from which it recomputes each call's root ([`super::call_settled_root`]) and the fold; and the chain of the
//! statements' `context` fields (Lean `Run.Transcript.Chained`). Seat signatures, the chain and the
//! recomputation of the roots are the verifier's, outside the proof; the record ciphertexts are
//! public. `call_body` checks the response and its root pins the answer's commitment, so a later
//! request's hole committed to the same 32 bytes carries the earlier answer's text (Lean
//! `Run.CarryOk`: the equality of the two commitments is a check on public data).
//!
//! **The proof is control-flow oblivious under a public envelope.** Without one a hiding
//! `sem_vm` proof publishes which regions ran and each region's activation count rounded up to a
//! power of two, and the size classes of its arena and sponge table: of a call, roughly how many
//! header lines, chunks, events, JSON values, scanned and copied bytes it had. A run is proved
//! under [`RunEnvelope`] instead, a function of the run's public parameters ([`RunParams`]) and
//! its number of calls, which prover and verifier compute alike: every region gets the lanes the
//! parameters allow it, the arena is laid out to [`RunEnvelope::arena_cells`] cells and the sponge
//! table to its bound, and the statement's remaining fuel is the envelope's ceiling. A verifier
//! builds the statement from public data alone ([`RunEnvelope::statement`]) and verifies the proof
//! under [`RunEnvelope::policy`]; a proof under any other envelope has another trace shape and is
//! refused.
//!
//! What a verifier still learns: the parameters and the number of calls; per call the signed
//! statement, the records (so each direction's record count, each record's length, the timing the
//! statements carry), the template's layout (its literal bytes, and the position and length of
//! each hidden run, so the request's length), the shown model and stop reason and the answer's
//! commitment; and the proof's `ret0`, the cell of the run's root record, which is
//! [`RunEnvelope::arena_cells`] plus two cells for each hash record the run allocates before it, a
//! count fixed by the number of calls and the committed runs of their layouts. It does not learn
//! the response's header lines, chunks, events, JSON values or how many bytes they span beyond what
//! the record lengths bound, nor any key update.
//!
//! The arena: the two tables at cells 0 and 4096; at [`CALL_ADVICE`] the run advice,
//! three cells `(list, 0)`, `(g0, g1)`, `(g2, g3)`; then the list, one cell `(call advice, 0)` a
//! call; then each call's area as [`super::append_call`] lays it; then zero cells up to
//! [`RunEnvelope::arena_cells`].

use panzk_zktls::pqtlsn_receipt::{PqtlsnKeccak, pqtlsn_wire::Keccak as _, statement_digest};

use super::{Arena, CALL_ADVICE, CallSide, FUEL, RespShape, ResponseKind, append_call};
use crate::sem_vm::{
    ArenaShape, CondSClkEnvelope, SemEffect, HashSpongeKind, SemExecution, SemHidingPolicy, SemOutcome, SemVmError, SemVmProgram,
    SemVmStatement,
};
use dsig_binfield::BinZkProfile;

/// The book (Lean `PanZk.WitnessedCall.Run.runBook`).
pub const WITNESSED_RUN_SEMBOOK: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/witnessed_run.sembook");

const SPONGE: HashSpongeKind = HashSpongeKind::TurboShake12;

/// The run book, loaded.
pub fn run_program() -> Result<SemVmProgram, SemVmError> {
    SemVmProgram::from_lean_book_bytes(WITNESSED_RUN_SEMBOOK)
}

/// One call of a run: its two directions, its request layout and the layout's run salts, and how
/// its response is read (a model API's event stream with its answer's salt, or one JSON document).
pub struct RunCall<'a> {
    pub request: CallSide<'a>,
    pub response: CallSide<'a>,
    pub blocks: &'a [[u64; 4]],
    pub salts: &'a [[u8; 32]],
    pub kind: ResponseKind,
}

fn words4(b: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// The public parameters of a run: for every call, the most of each quantity the envelope makes
/// room for. A prover and its verifier agree on them, as on the book; a call that exceeds one
/// cannot be proved under the envelope. "Bytes" of a direction are its records' ciphertext
/// lengths summed (each record's inner plaintext: content, type byte and padding), an upper bound
/// of the direction's application data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RunParams {
    /// Records of the request direction.
    pub request_records: u64,
    /// Ciphertext bytes of the request direction.
    pub request_bytes: u64,
    /// Hidden runs of the template's layout (body holes and credential values).
    pub request_runs: u64,
    /// Of those, the committed ones.
    pub committed_runs: u64,
    /// Records of the response direction, `close_notify` and tickets included.
    pub response_records: u64,
    /// Ciphertext bytes of the response direction.
    pub response_bytes: u64,
    /// `KeyUpdate` messages in each direction.
    pub key_updates: u64,
    /// Header lines of the response.
    pub header_lines: u64,
    /// HTTP chunks of the response, the last, empty one included.
    pub chunks: u64,
    /// Server-sent events of the body.
    pub events: u64,
    /// JSON values in the events' data, all events together, or in a body that is one JSON
    /// document (each member's value and each array element counts, and each top value).
    pub json_nodes: u64,
    /// Reveals of a JSON-document response at declared paths.
    pub json_reveals: u64,
    /// Steps of each reveal's path.
    pub path_steps: u64,
}

impl RunParams {
    /// A short agent turn: a request of up to 16 KiB (the system prompt, a few turns of
    /// conversation and the tool definitions, as a template with up to 16 hidden runs, 8 of them
    /// committed) in up to 16 records, and a streamed answer of up to 16 KiB in up to 64 records:
    /// up to 128 events of a few hundred bytes each (a `content_block_delta` carries a handful of
    /// tokens in about 130 bytes and six JSON values; `message_start` about 20 values), one HTTP
    /// chunk an event, 32 header lines, one key update a direction. About 500 tokens of answer.
    pub const AGENT_TURN: RunParams = RunParams {
        request_records: 16,
        request_bytes: 16 << 10,
        request_runs: 16,
        committed_runs: 8,
        response_records: 64,
        response_bytes: 16 << 10,
        key_updates: 1,
        header_lines: 32,
        chunks: 128,
        events: 128,
        json_nodes: 1024,
        json_reveals: 4,
        path_steps: 4,
    };

    /// A short tool-call turn: a request of up to 4 KiB (a short prompt or a tool's result, as a
    /// template with up to 8 hidden runs, 4 of them committed) in up to 4 records, and a streamed
    /// answer of up to 4 KiB in up to 16 records: a `tool_use` block whose input arrives in up to
    /// 32 events (`message_start`, the block's start, `input_json_delta`s, the stops,
    /// `message_delta`), one HTTP chunk an event, 256 JSON values, 24 header lines, one key update a
    /// direction.
    pub const SHORT_TOOL_TURN: RunParams = RunParams {
        request_records: 4,
        request_bytes: 4 << 10,
        request_runs: 8,
        committed_runs: 4,
        response_records: 16,
        response_bytes: 4 << 10,
        key_updates: 1,
        header_lines: 24,
        chunks: 32,
        events: 32,
        json_nodes: 256,
        json_reveals: 4,
        path_steps: 4,
    };

    fn fields(&self) -> [u64; 13] {
        [
            self.request_records,
            self.request_bytes,
            self.request_runs,
            self.committed_runs,
            self.response_records,
            self.response_bytes,
            self.key_updates,
            self.header_lines,
            self.chunks,
            self.events,
            self.json_nodes,
            self.json_reveals,
            self.path_steps,
        ]
    }
}

/// Hexadecimal digits of `n` (at least one).
fn hex_digits(n: u64) -> u64 {
    (64 - n.leading_zeros() as u64).div_ceil(4).max(1)
}

/// The quantities of one call the region bounds are written in, each an upper bound from
/// [`RunParams`].
struct CallBounds {
    /// Records of both directions.
    records: u64,
    /// Ciphertext bytes of both directions.
    bytes: u64,
    /// `chunk` lanes: 64-byte ciphertext chunks, `Σ ⌈ct / 64⌉ ≤ (bytes + 63 records) / 64` per
    /// direction (Lean `recStartSrc`: `nch = (ctLen + 63) >> 6`).
    ct_chunks: u64,
    /// Literal rows of the layout: one per request stream cell holding a literal byte (Lean
    /// `litBlocks`), so at most `⌈request bytes / 16⌉`.
    lit_rows: u64,
    /// Scanner calls (each `str_scan_part` once, then `str_scan_full` per whole 16 bytes, then
    /// `str_scan_part` once more at most; Lean `scanPartProg`, `scanFullProg`): one per hidden run
    /// (`runsProg`), the reason phrase (`entryProg`), two per header line (`hdrProg`), one per
    /// chunk size line (`chunkProg`), one per event's line before its data (`preW`), one per
    /// string, number and member key (`strProg`, `numProg`, `keyW`).
    scans: u64,
    /// Value commitments: the committed runs, the two shown values, the answer, and a JSON
    /// document's revealed values and their paths' keys.
    commits: u64,
}

impl CallBounds {
    fn of(p: &RunParams) -> Self {
        let dir_chunks = |bytes: u64, records: u64| (bytes + 63 * records).div_ceil(64);
        CallBounds {
            records: p.request_records + p.response_records,
            bytes: p.request_bytes + p.response_bytes,
            ct_chunks: dir_chunks(p.request_bytes, p.request_records) + dir_chunks(p.response_bytes, p.response_records),
            lit_rows: p.request_bytes.div_ceil(16),
            scans: p.request_runs + 1 + 2 * p.header_lines + p.chunks + p.events + 2 * p.json_nodes,
            commits: p.committed_runs + 3 + p.json_reveals * (p.path_steps + 1),
        }
    }
}

/// The activations one call makes of the region named `name`, at most, under `p`; `None` for a
/// region a call does not make (the run's own and the tables, [`per_run_lanes`]) or one this
/// function does not know. Each bound is read off the region's Lean program (named in brackets):
///
/// * records (`RecordBook`): `dir_root` once a direction; `kdf` once a direction and once a key
///   update (`recEndSrc`); `rec_start` once a record and once more where the request's records end
///   (a zero header); `chunk` once a 64-byte chunk; `rec_end` once a record.
/// * request (`RequestRegions`, `ValueCommit`): `req_check` once; `req_lits` once a literal row;
///   `req_runs` once a hidden run; `val_commit` once a commitment; `val_commit_block` once a
///   136-byte block of `salt ‖ value` (`blockProg`), the committed values spanning at most the
///   request's bytes and, shown and committed ones of the response, its bytes.
/// * scanner (`TextRegions`): `str_scan_part` twice a scanner call; `str_scan_full` once a whole
///   16 bytes scanned, the scanned spans lying in the request and the response once each.
/// * response (`ResponseStream`, `ResponseHttp`, `ResponseBody`, `ResponseJson`,
///   `ResponseReveal`): `resp_check`, `resp_body` once; `http_hdr` once a header line and once at
///   the blank line; `http_chunk` once a chunk; `hex_run` once a size digit and once at the end,
///   a size having at most the digits of the response's length; `sse_ev` once an event and once at
///   the end; `json_val` and each kind's region once a value at most; `json_tail` and
///   `json_members` once an element or member and once a container; `copy_run` once a 16 bytes
///   of each copy, at least once (`copyProg`: the body from the chunks, the shown values, the
///   answer's strings: each at most the response's bytes; one copy a chunk but the last, one a
///   shown value, one an event at most for the answer); `find_key` once a member it passes and once an
///   object's end, at most once an event for each object it searches; `first_at` once an event;
///   `text_at` once an event and once at the end; `json_lex` once a byte of an event's data or of
///   a JSON body; `json_cp` once a `\u` escape (six bytes).
/// * reveals of a JSON document (`ResponsePath`, `ResponseJsonReveal`): `json_reveals` once a
///   reveal and once at the end; `json_path` and `path_digest` once a step and once at a path's
///   end; `json_key` once a member passed and `json_nth` once an element passed, each at most the
///   document's values a reveal; `val_commit` once a key and once a value, `val_commit_block` over
///   keys and values (a path's keys are distinct keys of the document, each at most the response's
///   bytes together).
/// * `call_body` once, and one of its shapes once (`shape_model`; or `shape_json` with
///   `resp_check_json` and `resp_body_json`; or `shape_json_cl` with `resp_check_json_cl` and
///   `resp_body_json`, `http_hdr_cl` once a header line and once at the blank line, `dec_run` once
///   a digit of the body's length and once at the end).
fn call_lanes(name: &str, p: &RunParams) -> Option<u64> {
    let b = CallBounds::of(p);
    let (n, e, c, rs) = (p.json_nodes, p.events, p.chunks, p.response_bytes);
    Some(match name {
        "dir_root" => 2,
        "kdf" => 2 + 2 * p.key_updates,
        "rec_start" => b.records + 1,
        "chunk" => b.ct_chunks,
        "rec_end" => b.records,
        "req_check" | "resp_check" | "resp_body" | "call_body" | "shape_model" | "shape_json" | "resp_check_json"
        | "resp_body_json" | "shape_json_cl" | "resp_check_json_cl" => 1,
        "req_lits" => b.lit_rows,
        "req_runs" => p.request_runs,
        "val_commit" => b.commits,
        "val_commit_block" => (32 * b.commits + p.request_bytes + rs + 2 * p.json_reveals * rs) / 136 + b.commits,
        "json_reveals" => p.json_reveals + 1,
        "json_path" | "path_digest" => p.json_reveals * (p.path_steps + 1),
        "json_key" | "json_nth" => p.json_reveals * n,
        "str_scan_part" => 2 * b.scans,
        "str_scan_full" => b.bytes / 16,
        "json_val" | "json_null" | "json_true" | "json_false" | "json_num" | "json_str" | "json_arr" | "json_obj" => n,
        "json_tail" | "json_members" => 2 * n,
        "sse_ev" => e + 1,
        "copy_run" => 2 * rs / 16 + c + e + 2,
        "find_key" => n + e,
        "first_at" => e,
        "text_at" => e + 1,
        "hex_run" => c * (hex_digits(rs) + 1),
        "http_hdr" | "http_hdr_cl" => p.header_lines + 1,
        "dec_run" => rs.max(1).ilog10() as u64 + 2,
        "http_chunk" => c,
        "json_lex" => rs,
        "json_cp" => rs / 6 + 1,
        _ => return None,
    })
}

/// The activations a run makes of the regions it makes independently of its calls: each table
/// region its 4096 rows, `run_root` once, `run_step` once a call and once at the end, and the call
/// book's own entry `call_root` never (a run anchors the tables itself).
fn per_run_lanes(name: &str, calls: u64) -> Option<u64> {
    Some(match name {
        "str_table" => crate::witnessed_text::TABLE_ROWS as u64,
        "run_root" => 1,
        "run_step" => calls + 1,
        "call_root" => 0,
        _ => return None,
    })
}

/// `⌈log2 n⌉` (`0` for `n ≤ 1`).
fn log2_ceil(n: u64) -> usize {
    n.max(1).next_power_of_two().trailing_zeros() as usize
}

/// Hash records a call allocates: each direction's root (`dir_root`), each committed run's
/// commitment (`val_commit_block` on its last block), the response's `response` ([`RespShape::allocations`]:
/// the shape's root and, of a model API, the shown values' and the answer's commitments), the
/// call's root (`call_body`) and the run's accumulator after it (`run_step`).
fn call_allocations(committed: u64, response: u64) -> u64 {
    2 + committed + response + 1 + 1
}

/// The committed runs of a layout: the runs whose kind word is not zero (`RequestRegions`, "The
/// layout in the arena": the header block `[tag, N, nl, nr]`, `nl` literal rows, two blocks a run,
/// the first `[pos, len, state, kind]`).
pub fn committed_runs(blocks: &[[u64; 4]]) -> Result<u64, SemVmError> {
    let header = blocks.first().ok_or_else(|| SemVmError::InvalidProgram("empty layout".into()))?;
    let (nl, nr) = (header[2] as usize, header[3] as usize);
    let runs = blocks.get(1 + nl..).filter(|r| r.len() == 2 * nr).ok_or_else(|| {
        SemVmError::InvalidProgram(format!("layout of {} blocks for {nl} rows and {nr} runs", blocks.len()))
    })?;
    Ok(runs.chunks_exact(2).filter(|r| r[0][3] != 0).count() as u64)
}

/// The public envelope of a run: its parameters, its number of calls, the cells its arena is laid
/// out to and the [`CondSClkEnvelope`] the proof is padded to. A function of [`RunParams`] and the
/// number of calls only ([`Self::for_params`]); the prover and the verifier each compute it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunEnvelope {
    pub params: RunParams,
    pub calls: u64,
    /// The run book's entry `run_root`, read from the book.
    pub entry: u64,
    /// The cells of every run's arena under this envelope before the book runs: tables, advice,
    /// each call's area, then zero cells. Even, so the hash records the run allocates follow it
    /// two cells apart.
    pub arena_cells: u64,
    pub envelope: CondSClkEnvelope,
}

impl RunEnvelope {
    /// The envelope of a run of `calls` calls under `params` for the run book `prog`: each
    /// region's lanes `⌈log2⌉` of `calls` times [`call_lanes`] plus [`per_run_lanes`], keyed by the
    /// region's name in the book (a region whose name neither knows is refused, so a new region
    /// gets its bound before a run can be proved); the arena of [`Self::arena_cells`] cells and
    /// the hash records the run allocates; the sponge table of the run's one-block hashes; the
    /// fuel ceiling the lanes give.
    pub fn for_params(prog: &SemVmProgram, params: &RunParams, calls: u64) -> Result<Self, SemVmError> {
        if calls == 0 || calls >= 1 << 16 || params.fields().iter().any(|&f| f >= 1 << 32) {
            return Err(SemVmError::InvalidProgram(format!("run parameters out of range: {calls} calls, {params:?}")));
        }
        let mut region_lane_vars = Vec::with_capacity(prog.regions().len());
        // The one-block hashes and the allocated cells the run makes, at most: each region's lanes
        // times the hash ports and the allocated cells its emitted program holds (an allocation of
        // `n` cells is aligned to `n`, so it takes at most `2 n - 1` cells).
        let (mut hashes, mut alloc_cells) = (0u64, 0u64);
        for r in prog.regions() {
            let lanes = match (call_lanes(&r.name, params), per_run_lanes(&r.name, calls)) {
                (Some(n), None) => calls * n,
                (None, Some(n)) => n,
                _ => return Err(SemVmError::InvalidProgram(format!("the run envelope has no bound for region {}", r.name))),
            };
            region_lane_vars.push(log2_ceil(lanes));
            for e in &r.effects {
                match e {
                    SemEffect::Hash(_) => hashes += lanes,
                    SemEffect::Alloc { cells, .. } => alloc_cells += lanes * (2 * cells.len() as u64 - 1),
                    _ => {}
                }
            }
        }
        let b = CallBounds::of(params);
        // A call's area (`append_call`): four advice cells; per direction (`append_direction`)
        // eleven root advice cells, two cells and four a chunk per record, a zero cell, six advice
        // cells a record, the stream (a cell a 16 bytes) and two zero cells; the layout
        // (`append_layout`): an alignment cell, six header cells, two a literal row, six a run; the
        // response's cells (`append_response`): eleven advice and public cells, two a header line
        // and two at the end, two a chunk, the body stream and two zero cells, the canonical stream
        // (the lexed data values, no longer than the body) and two zero cells, two an event and
        // two at the end, the trees (two a value, at most two more as a member and two for its
        // container), the shown values' and the answer's streams (at most the response's bytes,
        // two zero cells each), the salt (two cells and two zero cells) and the commitment (two);
        // three cells of the shown values' salt. A JSON document's cells (`append_response_json`)
        // are the same head, chunk, body and canonical cells and trees, no events, and its reveals'
        // (`json_reveals`): the path stream (at most the response's bytes, two zero cells), and a
        // reveal two cells, three a path step and three at its end, an advice cell a member a key
        // passes (at most the document's values a step), the salt (two cells and two zero cells).
        let dir = |records: u64, bytes: u64| 11 + 8 * records + 4 * (bytes + 63 * records).div_ceil(64) + 1 + bytes.div_ceil(16) + 2;
        let response_cells = 11
            + 2 * (params.header_lines + 1)
            + 2 * params.chunks
            + params.response_bytes.div_ceil(16)
            + 2
            + params.response_bytes.div_ceil(16)
            + 2
            + 2 * (params.events + 1)
            + 6 * params.json_nodes
            + params.response_bytes.div_ceil(16)
            + 3
            + 6
            + 4
            + 2
            + params.response_bytes.div_ceil(16)
            + 2
            + params.json_reveals * (2 + 3 * (params.path_steps + 1) + params.path_steps * params.json_nodes + 4);
        let call_cells = 4
            + dir(params.request_records, params.request_bytes)
            + dir(params.response_records, params.response_bytes)
            + 1
            + 6
            + 2 * b.lit_rows
            + 6 * params.request_runs
            + response_cells
            + 3;
        let arena_cells = (CALL_ADVICE + 3 + calls + calls * call_cells).next_multiple_of(2);
        let mut log_k = log2_ceil(2 * (arena_cells + alloc_cells));
        log_k += log_k % 2;
        let envelope = CondSClkEnvelope::new(region_lane_vars, Some(ArenaShape { log_k }), Some(log2_ceil(hashes).max(1)));
        envelope.to_trace_shape(prog)?;
        Ok(RunEnvelope { params: *params, calls, entry: super::region_id(prog, "run_root", 0)?, arena_cells, envelope })
    }

    /// The hiding policy a run under this envelope is proved and verified with.
    pub fn policy(&self, profile: BinZkProfile) -> SemHidingPolicy<'_> {
        SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &self.envelope)
    }

    /// The cell of the run's root record: the last of the hash records the run allocates after
    /// its [`Self::arena_cells`] cells, two cells apart (`run_root`'s accumulator, then per call
    /// [`call_allocations`] of its layout's committed runs and its response's shape).
    pub fn root_cell(&self, committed: &[u64], shapes: &[RespShape]) -> u64 {
        let allocations: u64 =
            1 + committed.iter().zip(shapes).map(|(&k, sh)| call_allocations(k, sh.allocations())).sum::<u64>();
        self.arena_cells + 2 * (allocations - 1)
    }

    /// The statement a verifier checks a run's proof against, from public data alone: the entry
    /// `run_root` on the run advice, the number of calls, the fuel ceiling of the envelope,
    /// outcome `Ok`, the root record's cell ([`Self::root_cell`] of each call's layout and
    /// response shape), and the settled root of the identifier and the calls' roots
    /// ([`run_settled_root`]), each recomputed from that call's signed commitments, records,
    /// template layout and response shape with its reveals ([`super::call_settled_root`]).
    pub fn statement(
        &self,
        prog: &SemVmProgram,
        run_id: &[u8; 32],
        call_roots: &[[u64; 4]],
        layouts: &[&[[u64; 4]]],
        shapes: &[RespShape],
    ) -> Result<SemVmStatement, SemVmError> {
        if call_roots.len() as u64 != self.calls || layouts.len() as u64 != self.calls || shapes.len() as u64 != self.calls {
            return Err(SemVmError::InvalidStatement(format!(
                "a run of {} calls under an envelope of {}",
                call_roots.len(),
                self.calls
            )));
        }
        let committed = layouts.iter().map(|l| committed_runs(l)).collect::<Result<Vec<_>, _>>()?;
        Ok(SemVmStatement {
            entry_region: self.entry,
            arg0: CALL_ADVICE,
            arg1: self.calls,
            fuel_limit: FUEL,
            pre_root: [0; 4],
            ret0: self.root_cell(&committed, shapes),
            fuel_out: FUEL.saturating_sub(self.envelope.resolved_fuel_bucket(prog).fuel_envelope),
            outcome: SemOutcome::Ok,
            settled_root: run_settled_root(run_id, call_roots),
            args: vec![],
            outs: vec![],
        })
    }

    /// Whether a native execution fits the envelope, naming the first region that does not.
    fn check_fits(&self, prog: &SemVmProgram, exec: &SemExecution) -> Result<(), SemVmError> {
        for (r, (&n, &lv)) in prog.regions().iter().zip(exec.activation_counts.iter().zip(&self.envelope.region_lane_vars)) {
            if n > 1 << lv {
                return Err(SemVmError::Execution(format!(
                    "region {} ran {n} times, more than the {} lanes the run's parameters allow",
                    r.name,
                    1u64 << lv
                )));
            }
        }
        self.envelope.check_execution_fits_for(prog, exec)
    }
}

/// Lay out the run's arena to the envelope's cells and run the book natively on the run `run_id`
/// of `calls`, in order; with the execution, each call's response shape with what it reveals
/// (public: the verifier's input to [`super::call_settled_root`]). Refuses a run that does not
/// fit `envelope`.
pub fn execute_run(
    prog: &SemVmProgram,
    envelope: &RunEnvelope,
    run_id: &[u8; 32],
    calls: &[RunCall<'_>],
) -> Result<(SemExecution, Vec<RespShape>), SemVmError> {
    if calls.len() as u64 != envelope.calls {
        return Err(SemVmError::Execution(format!("a run of {} calls under an envelope of {}", calls.len(), envelope.calls)));
    }
    let mut ar = Arena::with_tables(prog)?;
    let g = words4(run_id);
    let adv = ar.cell(0, 0);
    ar.cell(g[0], g[1]);
    ar.cell(g[2], g[3]);
    let list = (ar.0.len() / 2) as u64;
    for _ in calls {
        ar.cell(0, 0);
    }
    ar.set(adv, list, 0);
    let mut reveals = Vec::with_capacity(calls.len());
    for (i, c) in calls.iter().enumerate() {
        let request = CallSide { secret: c.request.secret, records: c.request.records };
        let response = CallSide { secret: c.response.secret, records: c.response.records };
        let (call, _, _, r) = append_call(&mut ar, prog, request, response, c.blocks, c.salts, c.kind.clone())?;
        ar.set(list + i as u64, call, 0);
        reveals.push(r);
    }
    debug_assert_eq!(adv, CALL_ADVICE);
    let cells = (ar.0.len() / 2) as u64;
    if cells > envelope.arena_cells {
        return Err(SemVmError::Execution(format!(
            "the run's arena takes {cells} cells, more than the {} its parameters allow",
            envelope.arena_cells
        )));
    }
    ar.0.resize(2 * envelope.arena_cells as usize, 0);
    let exec = prog.execute(envelope.entry, CALL_ADVICE, envelope.calls, FUEL, [0; 4], ar.0)?;
    envelope.check_fits(prog, &exec)?;
    Ok((exec, reveals))
}

/// The run's settled root (Lean `foldRoots`): from the identifier's words, one sponge hash of the
/// accumulator and each call's root ([`super::call_settled_root`]), in order.
pub fn run_settled_root(run_id: &[u8; 32], call_roots: &[[u64; 4]]) -> [u64; 4] {
    call_roots.iter().fold(words4(run_id), |a, r| SPONGE.hash64([a[0], a[1], a[2], a[3], r[0], r[1], r[2], r[3]]))
}

/// The context of the call at `index` of run `run` after the call whose signed statement has
/// Keccak-256 `prev` (zero at index 0), authorized by what `auth` digests (zero for none): Lean
/// `PanZk.WitnessedCall.Run.context`, Keccak-256 of
/// `"witnessed-call/context/v1" ‖ run ‖ index (8 bytes, little-endian) ‖ prev ‖ auth`.
pub fn run_context(run: &[u8; 32], index: u64, prev: &[u8; 32], auth: &[u8; 32]) -> [u8; 32] {
    PqtlsnKeccak.hashv(&[b"witnessed-call/context/v1", run, &index.to_le_bytes(), prev, auth])
}

/// One call as the chain check reads it: its signed statement's bytes, the statement's `context`
/// and the call's authorization digest.
pub struct ChainLink<'a> {
    pub statement: &'a [u8],
    pub context: [u8; 32],
    pub auth: [u8; 32],
}

/// The chain check of Lean `Run.Transcript.Chained` on the calls' signed statements, in order:
/// each statement's `context` is [`run_context`] of its position, the digest of the statement
/// before it ([`statement_digest`]) and its authorization digest.
pub fn check_chain(run: &[u8; 32], calls: &[ChainLink<'_>]) -> Result<(), SemVmError> {
    let mut prev = [0u8; 32];
    for (i, c) in calls.iter().enumerate() {
        if c.context != run_context(run, i as u64, &prev, &c.auth) {
            return Err(SemVmError::InvalidStatement(format!("call {i} is not at position {i} of this run after the call before it")));
        }
        prev = statement_digest(c.statement);
    }
    Ok(())
}
