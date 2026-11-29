//! The shape of the externalized program `crates/panzk-zkvm/sha-msg.sexp`: which of its variables are
//! public inputs, requests and responses, and the memory cycle of each event.
//!
//! These tables restate the variable numbering of the program text; `tests/slice.rs` checks
//! them against the emitter's columns (a request variable's final value is the address of its
//! event's cell, a response variable's initial value is what its cycle reads).

/// `"panzkv01"` as a little-endian word.
pub const MAGIC: u64 = u64::from_le_bytes(*b"panzkv01");

pub const LOG_CELLS: usize = 4;
pub const CELLS: usize = 1 << LOG_CELLS;
pub const LOG_CYCLES: usize = 5;
pub const CYCLES: usize = 1 << LOG_CYCLES;
/// Cells the secret input fills: magic, length, four payload words.
pub const INPUT_CELLS: usize = 6;

/// Variables of the program.
pub const VARS: usize = 32;
/// Words of an input or output state: the variables, the clock, `ok`.
pub const IO_WORDS: usize = VARS + 2;
pub const WORD_CLOCK: usize = VARS;
pub const WORD_OK: usize = VARS + 1;

pub const VAR_BASE: usize = 0;
pub const VAR_DIGEST: usize = 1;
pub const VAR_RESULT: usize = 5;

/// First cycle of the call's four reads, and of its four writes.
pub const CALL_READS: usize = 8;
pub const CALL_WRITES: usize = 12;

/// What a word of the program's input state is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Input {
    Base,
    /// Word `i` of the public digest.
    Digest(usize),
    /// A variable the program assigns before reading, or the clock: zero.
    Zero,
    /// The flag `ok`: one.
    Ok,
    /// A response variable: the value read in this cycle.
    Response(usize),
}

pub fn input_role(word: usize) -> Input {
    match word {
        VAR_BASE => Input::Base,
        1..=4 => Input::Digest(word - VAR_DIGEST),
        26 => Input::Response(6),
        27 => Input::Response(7),
        28..=31 => Input::Response(16 + word - 28),
        WORD_OK => Input::Ok,
        _ => Input::Zero,
    }
}

/// One cycle of the memory trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The secret input: write this cell.
    Input(usize),
    /// A load of `cell`; the program's request variable holds its address.
    Load { request: usize, cell: usize },
    /// A read of the call's input.
    CallRead { request: usize, cell: usize },
    /// A write of word `word` of the call's output.
    CallWrite { request: usize, cell: usize, word: usize },
    /// No event: a read that nothing looks at.
    Idle,
}

pub const SCHEDULE: [Event; CYCLES] = {
    let mut s = [Event::Idle; CYCLES];
    let mut k = 0;
    while k < INPUT_CELLS {
        s[k] = Event::Input(k);
        k += 1;
    }
    s[6] = Event::Load { request: 12, cell: 0 };
    s[7] = Event::Load { request: 13, cell: 1 };
    let mut i = 0;
    while i < 4 {
        s[CALL_READS + i] = Event::CallRead { request: 14 + i, cell: 2 + i };
        s[CALL_WRITES + i] = Event::CallWrite { request: 18 + i, cell: 6 + i, word: i };
        s[16 + i] = Event::Load { request: 22 + i, cell: 6 + i };
        i += 1;
    }
    s
};
