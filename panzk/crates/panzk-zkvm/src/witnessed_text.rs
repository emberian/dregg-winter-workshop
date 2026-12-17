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
//! Rust holds no copy of the automaton: the table comes out of the loaded book.

use crate::sem_vm::{SemEffect, SemVmError, SemVmProgram};

/// The Lean-emitted string-body check book.
pub const STR_CHECK_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_str_check.sembook");
/// SHA-256 of [`STR_CHECK_SEMBOOK`].
pub const STR_CHECK_SEMBOOK_SHA256: &str = "4430b507c63430c050e9715a2ef30b7be65ac54aec6e756c65fc5b62c839e781";

/// The Lean-emitted request check for the example template (Lean `RequestRegions.reqBook
/// ReqExample.pieces`): `Example.lean`'s messages body behind a request line, `Host`, a credential
/// header and two public headers.
pub const REQUEST_EXAMPLE_SEMBOOK: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_request_example.sembook");
/// SHA-256 of [`REQUEST_EXAMPLE_SEMBOOK`].
pub const REQUEST_EXAMPLE_SEMBOOK_SHA256: &str = "8ee04ec6698bf770e15f46939b66ff7bee0959fa5a04fb263ac753938b6fca3d";
/// The request bytes the example layout is for (Lean `ReqExample.request`, emitted with the book).
pub const REQUEST_EXAMPLE_BYTES: &[u8] = include_bytes!("../artifacts/sem_vm/witnessed_call_request_example.bin");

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

/// Load the pinned example request check book. Entry region `req_check` on `(base, 0)` checks the
/// request stream at cell `base` against the layout (literal bytes through the `lit_chain` table,
/// hidden runs through the scanner); Lean `reqBook_requestBytes`: a run with outcome `Ok` has the
/// stream equal to `requestBytes` of the template with UTF-8 strings in the body's holes and
/// header-safe credentials.
pub fn request_example_program() -> Result<SemVmProgram, SemVmError> {
    if sha256_hex(REQUEST_EXAMPLE_SEMBOOK) != REQUEST_EXAMPLE_SEMBOOK_SHA256 {
        return Err(SemVmError::InvalidProgram("pinned Lean book 'witnessed_call_request_example' SHA-256 mismatch".into()));
    }
    SemVmProgram::from_lean_book_bytes(REQUEST_EXAMPLE_SEMBOOK)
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
