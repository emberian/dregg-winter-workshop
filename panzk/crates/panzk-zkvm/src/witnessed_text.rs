//! The witnessed call's text layer on `sem_vm`: the Lean-emitted books that check the request
//! and response plaintexts as text (Lean `PanZk.WitnessedCall.TextRegions`), and the arena layout
//! they read.
//!
//! **Streams.** A plaintext byte stream lies in the arena as consecutive cells: cell `base + c`
//! holds bytes `16c .. 16c + 7` in its first word and `16c + 8 .. 16c + 15` in its second, each
//! word little-endian ([`stream_words`]; Lean `streamByte`). Bytes past the stream's end in its
//! last cell are not read.
//!
//! **The string-body check** ([`str_check_program`], `witnessed_call_str_check.sembook`, Lean
//! `strCheckBook`). Entry region `str_check` on `(pos, len)` scans bytes `pos .. pos + len` of the
//! stream at cell [`STREAM_CELL`] with the string-body automaton (Lean `TextScan.strScanStep`),
//! one arena read of its transition table per byte, and traps unless the automaton ends in its
//! accepting state. The table lies at cells [`TABLE_CELL`] `.. + 4096` (first word the next state,
//! second zero) and the book certifies that copy against the public table it carries
//! ([`transition_table`]). Lean `strCheckBook_sound`: a run with outcome `Ok` has the run equal to
//! the canonical (RFC 8785) escaped form of a UTF-8 string, on any heap.
//!
//! **The request check** ([`request_program`], `witnessed_call_request.sembook`, Lean
//! `RequestRegions.reqBook`): one book for every call template and every choice of hidden lengths.
//! The request's layout (literal bytes at their positions, hidden runs with their positions,
//! lengths, automaton and, for a committed hole, its commitment) is public data in the arena, as
//! Lean `layoutBlocks` four-word blocks, each run followed by its salt, 32 bytes of advice no digest
//! covers ([`request_arena`]). Entry `req_main` on `(base, lay)` checks the stream at `base`
//! against the layout at `lay`, computes the value commitment of each committed run with its salt
//! (`val_commit`, Lean `ValueCommit`), and returns the hash record of the layout's chain digest,
//! the proof's public root ([`layout_digest`], Lean `chainDigest`). Lean `reqBook_request`: a run
//! with outcome `Ok` returns `chainDigest` of the layout in the arena, and when that layout is the
//! template's the stream is `requestBytes` of the template with its body rendered from UTF-8
//! strings that are the shown values in its shown holes and open the commitments in its committed
//! holes (`HoleAgrees realPrimitives`), and header-safe credentials. A verifier holding the
//! template compares the public root with the digest of the template's layout.
//!
//! **The value commitment** ([`value_commit_program`], `witnessed_call_value_commit.sembook`, Lean
//! `ValueCommit.commitBook`). Entry `commit_example` on `(pos, len)` runs `val_commit` on bytes
//! `pos .. pos + len` of the stream at cell [`COMMIT_STREAM_CELL`] with the salt in cells `0, 1`,
//! and returns the hash record of `TurboSHAKE256(salt ‖ run, 0x2A)[0..32]` as four little-endian
//! words (Lean `commitBook_sound`). The request book runs the same two regions on committed holes.
//!
//! Rust holds no copy of the automaton or of the layout: the table comes out of the loaded book and
//! the layout blocks out of Lean.

use crate::sem_vm::{HashSpongeKind, SemEffect, SemVmError, SemVmProgram};

/// The Lean-emitted string-body check book.
pub const STR_CHECK_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_str_check.sembook");
/// SHA-256 of [`STR_CHECK_SEMBOOK`].
pub const STR_CHECK_SEMBOOK_SHA256: &str = "e400c40e0b4f4f62bb477783e3ccac5dbf4f876c8a5fa4c344c6cbf4a60fe9bb";

/// The Lean-emitted request check (Lean `RequestRegions.reqBook`).
pub const REQUEST_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_request.sembook");
/// SHA-256 of [`REQUEST_SEMBOOK`].
pub const REQUEST_SEMBOOK_SHA256: &str = "82bca7e977a8f8b4d731e50de95e018b9f4926ece63f74af82c8a9c40d409c48";
/// The example request (Lean `ReqExample.request`): `Example.lean`'s messages body behind the
/// headers of the notarized `witnessed-call` fixture's request (a credential header, then three
/// public headers), with a placeholder credential of the fixture's length.
pub const REQUEST_EXAMPLE_BYTES: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_request_example.bin");
/// The example request's layout blocks (Lean `layoutBlocks ReqExample.views ReqExample.pieces`),
/// four little-endian words a block.
pub const REQUEST_EXAMPLE_LAYOUT: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_request_example.layout");
/// The example's salts, 32 bytes a run in the layout's order (Lean `ReqExample.runSalts`): the
/// system prompt's commitment salt, zeros for the runs that are not committed.
pub const REQUEST_EXAMPLE_SALTS: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_request_example.salts");

/// The Lean-emitted value commitment book (Lean `ValueCommit.commitBook`).
pub const VALUE_COMMIT_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_value_commit.sembook");
/// SHA-256 of [`VALUE_COMMIT_SEMBOOK`].
pub const VALUE_COMMIT_SEMBOOK_SHA256: &str = "71fbe8d43c9978a86f6299028eddb648d5fba260246f2a468bb2bbe06e7c1bea";
/// The cell where the value commitment book's stream starts (Lean `commitStreamBase`); its salt is
/// in cells `0` and `1`.
pub const COMMIT_STREAM_CELL: u64 = 16;

/// The Lean-emitted check of a streamed messages response (Lean
/// `PanZk.WitnessedCall.Resp.Stream.book`): entry `resp_check` on `(ra, pub)` reads the opened
/// plaintext as one HTTP/1.1 response (status line `HTTP/1.1 200`, header lines with no
/// `Content-Length` and `Transfer-Encoding: chunked` first, the chunks copied into the body
/// stream), reads the body as an event stream over parse trees the prover lays in the arena, and
/// checks the reveals `model`, `stop_reason` (shown) and the concatenated `delta.text`
/// (committed). Lean `Stream.book_sound` says what a run with outcome `Ok` establishes on any heap;
/// `crate::witnessed_response` lays out the arena. The string automaton's table lies at cell
/// [`TABLE_CELL`], the second automaton's at [`RESPONSE_TABLE2_CELL`].
pub const RESPONSE_STREAM_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/sem_vm/witnessed_call_response_stream.sembook");
/// SHA-256 of [`RESPONSE_STREAM_SEMBOOK`].
pub const RESPONSE_STREAM_SEMBOOK_SHA256: &str = "daa38b98bb5fb70afe168dec90f23be00f2893e925fb90ed1e56bf399422e113";
/// The cell where the response book's second transition table starts (Lean `Stream.table2Base`).
pub const RESPONSE_TABLE2_CELL: u64 = 4096;

/// The cell where the string-body check reads its transition table (Lean: the entry's `tb`).
pub const TABLE_CELL: u64 = 0;
/// The cell where the string-body check's stream starts (Lean `streamBase`).
pub const STREAM_CELL: u64 = 4096;
/// Rows of the transition table: state `s` and byte `b` at row `256 s + b`.
pub const TABLE_ROWS: usize = 4096;

fn sha256_hex(bytes: &[u8]) -> String {
    dsig_realcrypto::sha256::sha256(bytes).iter().map(|b| format!("{b:02x}")).collect()
}

/// Load the pinned string-body check book.
pub fn str_check_program() -> Result<SemVmProgram, SemVmError> {
    if sha256_hex(STR_CHECK_SEMBOOK) != STR_CHECK_SEMBOOK_SHA256 {
        return Err(SemVmError::InvalidProgram("pinned Lean book 'witnessed_call_str_check' SHA-256 mismatch".into()));
    }
    SemVmProgram::from_lean_book_bytes(STR_CHECK_SEMBOOK)
}

/// Load the pinned request check book.
pub fn request_program() -> Result<SemVmProgram, SemVmError> {
    if sha256_hex(REQUEST_SEMBOOK) != REQUEST_SEMBOOK_SHA256 {
        return Err(SemVmError::InvalidProgram("pinned Lean book 'witnessed_call_request' SHA-256 mismatch".into()));
    }
    SemVmProgram::from_lean_book_bytes(REQUEST_SEMBOOK)
}

/// Load the pinned value commitment book.
pub fn value_commit_program() -> Result<SemVmProgram, SemVmError> {
    if sha256_hex(VALUE_COMMIT_SEMBOOK) != VALUE_COMMIT_SEMBOOK_SHA256 {
        return Err(SemVmError::InvalidProgram("pinned Lean book 'witnessed_call_value_commit' SHA-256 mismatch".into()));
    }
    SemVmProgram::from_lean_book_bytes(VALUE_COMMIT_SEMBOOK)
}

/// Load the pinned body check of a streamed messages response.
pub fn response_stream_program() -> Result<SemVmProgram, SemVmError> {
    if sha256_hex(RESPONSE_STREAM_SEMBOOK) != RESPONSE_STREAM_SEMBOOK_SHA256 {
        return Err(SemVmError::InvalidProgram(
            "pinned Lean book 'witnessed_call_response_stream' SHA-256 mismatch".into(),
        ));
    }
    SemVmProgram::from_lean_book_bytes(RESPONSE_STREAM_SEMBOOK)
}

/// A layout's blocks from their little-endian bytes (four words a block).
pub fn layout_blocks(bytes: &[u8]) -> Result<Vec<[u64; 4]>, SemVmError> {
    if bytes.len() % 32 != 0 || bytes.is_empty() {
        return Err(SemVmError::InvalidProgram(format!("layout of {} bytes", bytes.len())));
    }
    Ok(bytes
        .chunks_exact(32)
        .map(|b| core::array::from_fn(|k| u64::from_le_bytes(b[8 * k..8 * k + 8].try_into().unwrap())))
        .collect())
}

/// The chain digest of blocks from `h` (Lean `chainDigest`): one 64-byte sponge of the book's kind
/// per block, on the running digest and the block.
pub fn layout_digest(kind: HashSpongeKind, h: [u64; 4], blocks: &[[u64; 4]]) -> [u64; 4] {
    blocks.iter().fold(h, |h, b| kind.hash64([h[0], h[1], h[2], h[3], b[0], b[1], b[2], b[3]]))
}

/// Run salts from their bytes (32 a run).
pub fn run_salts(bytes: &[u8]) -> Result<Vec<[u8; 32]>, SemVmError> {
    if bytes.len() % 32 != 0 {
        return Err(SemVmError::InvalidProgram(format!("salts of {} bytes", bytes.len())));
    }
    Ok(bytes.chunks_exact(32).map(|b| b.try_into().unwrap()).collect())
}

/// The initial arena of the request book: the transition table at [`TABLE_CELL`], the request
/// stream at [`STREAM_CELL`], then the layout at the returned cell `lay` ([`append_layout`]).
pub fn request_arena(
    prog: &SemVmProgram,
    request: &[u8],
    blocks: &[[u64; 4]],
    salts: &[[u8; 32]],
) -> Result<(Vec<u64>, u64), SemVmError> {
    let mut arena = text_arena(prog, request)?;
    let lay = append_layout(&mut arena, prog.hash_kind(), blocks, salts)?;
    Ok((arena, lay))
}

/// Append a layout to an arena at the next even cell, which it returns (Lean `RequestRegions`,
/// "The layout in the arena"): its header block, the digest after the literal rows and the final
/// digest (two cells each), the literal rows (two cells each), then each run's two blocks and its
/// salt (`salts[k]` for run `k`, zero where there is none), six cells a run.
pub fn append_layout(
    arena: &mut Vec<u64>,
    kind: HashSpongeKind,
    blocks: &[[u64; 4]],
    salts: &[[u8; 32]],
) -> Result<u64, SemVmError> {
    let header = *blocks.first().ok_or_else(|| SemVmError::InvalidProgram("empty layout".into()))?;
    let (nl, nr) = (header[2] as usize, header[3] as usize);
    if blocks.len() != 1 + nl + 2 * nr || salts.len() > nr {
        return Err(SemVmError::InvalidProgram(format!(
            "layout of {} blocks and {} salts for {nl} rows and {nr} runs",
            blocks.len(),
            salts.len()
        )));
    }
    if arena.len() % 4 != 0 {
        arena.extend([0, 0]);
    }
    let lay = (arena.len() / 2) as u64;
    let mid = layout_digest(kind, [0; 4], &blocks[..1 + nl]);
    let end = layout_digest(kind, [0; 4], blocks);
    arena.extend(header);
    arena.extend(mid);
    arena.extend(end);
    for b in &blocks[1..1 + nl] {
        arena.extend(b);
    }
    for (k, run) in blocks[1 + nl..].chunks_exact(2).enumerate() {
        arena.extend(run[0]);
        arena.extend(run[1]);
        arena.extend(stream_words(salts.get(k).unwrap_or(&[0; 32])));
    }
    Ok(lay)
}

/// The automaton's transition table as the book carries it: entry `256 s + b` is the state after
/// byte `b` from state `s`.
pub fn transition_table(prog: &SemVmProgram) -> Result<Vec<u64>, SemVmError> {
    let region = prog
        .regions()
        .iter()
        .find(|r| r.name == "str_table")
        .ok_or_else(|| SemVmError::InvalidProgram("no region str_table".into()))?;
    let port = region
        .effects
        .iter()
        .find_map(|e| match e {
            SemEffect::TableRead(p) => Some(p),
            _ => None,
        })
        .ok_or_else(|| SemVmError::InvalidProgram("str_table reads no public table".into()))?;
    let rows: Vec<u64> = port.rows().map(|r| r[0]).collect();
    if rows.len() != TABLE_ROWS {
        return Err(SemVmError::InvalidProgram(format!("transition table has {} rows", rows.len())));
    }
    Ok(rows)
}

/// The arena words of a byte stream: two words per cell, little-endian, the last cell zero-padded.
pub fn stream_words(bytes: &[u8]) -> Vec<u64> {
    let cells = bytes.len().div_ceil(16);
    let mut padded = bytes.to_vec();
    padded.resize(16 * cells, 0);
    padded.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect()
}

/// The initial arena of a text book (one with the `str_table` region) over `stream`: the
/// transition table at [`TABLE_CELL`], the stream at [`STREAM_CELL`].
pub fn text_arena(prog: &SemVmProgram, stream: &[u8]) -> Result<Vec<u64>, SemVmError> {
    let table = transition_table(prog)?;
    let mut arena = vec![0u64; 2 * STREAM_CELL as usize];
    for (v, next) in table.iter().enumerate() {
        arena[2 * (TABLE_CELL as usize + v)] = *next;
    }
    arena.extend(stream_words(stream));
    Ok(arena)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn response_stream_book_loads_with_its_regions_in_id_order() {
        let prog = response_stream_program().unwrap();
        let names: Vec<&str> = prog.regions().iter().map(|r| r.name.as_str()).collect();
        assert_eq!(names.len(), 32);
        assert_eq!(names[0], "resp_check");
        assert_eq!(&names[1..5], ["str_scan_part", "str_scan_full", "str_table", "str_table"]);
        assert_eq!(names[15], "sse_ev");
        assert_eq!(&names[17..19], ["val_commit", "val_commit_block"]);
        assert_eq!(&names[28..32], ["resp_body", "hex_run", "http_hdr", "http_chunk"]);
    }

    #[test]
    fn stream_words_pack_little_endian_cells() {
        let bytes: Vec<u8> = (0u8..20).collect();
        let w = stream_words(&bytes);
        assert_eq!(w.len(), 4);
        assert_eq!(w[0], u64::from_le_bytes([0, 1, 2, 3, 4, 5, 6, 7]));
        assert_eq!(w[1], u64::from_le_bytes([8, 9, 10, 11, 12, 13, 14, 15]));
        assert_eq!(w[2], u64::from_le_bytes([16, 17, 18, 19, 0, 0, 0, 0]));
        assert_eq!(w[3], 0);
    }
}
