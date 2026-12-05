//! The shape of the externalized program `PanZk.Zkvm.sliceK k` for a payload of `k` words:
//! which of its variables are public inputs, requests and responses, and the memory cycle of
//! each event.
//!
//! These restate the variable numbering of `lean/PanZk/Zkvm/Slice.lean` (`reqVar`, `respVar`);
//! `tests/slice.rs` checks them against the program's own wires (a request variable ends as the
//! address of its event's cell, a response variable starts as the value its cycle reads), and,
//! for `k = 4`, against the wires the Lean emitter computed.

/// `"panzkv01"` as a little-endian word.
pub const MAGIC: u64 = u64::from_le_bytes(*b"panzkv01");

pub const VAR_BASE: usize = 0;
pub const VAR_DIGEST: usize = 1;
pub const VAR_RESULT: usize = 5;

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

/// One cycle of the memory trace.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The secret input: write this cell.
    Input(usize),
    /// A load of `cell`; the program's request variable holds its address.
    Load { request: usize, cell: usize },
    /// A read of word `word` of the call's input.
    CallRead { request: usize, cell: usize, word: usize },
    /// A write of word `word` of the call's output.
    CallWrite { request: usize, cell: usize, word: usize },
    /// No event: a read of the one cell nothing writes.
    Idle,
}

/// The program for a payload of `k` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape {
    pub k: usize,
    /// The trace has at least `2^min_log_cycles` cycles (idle cycles fill it).
    min_log_cycles: usize,
}

/// Cycles of the zero-knowledge slice's trace: Twist in zero knowledge needs `2^log_t >= 640`
/// for the joint rank of the two claims on each write-address column.
pub const ZK_LOG_CYCLES: usize = 10;

impl Shape {
    pub fn new(k: usize) -> Self {
        assert!(k >= 1, "a payload of at least one word");
        Self { k, min_log_cycles: 0 }
    }

    /// The shape of the zero-knowledge slice: the trace padded to `2^ZK_LOG_CYCLES` cycles.
    pub fn zero_knowledge(k: usize) -> Self {
        Self { min_log_cycles: ZK_LOG_CYCLES, ..Self::new(k) }
    }

    /// Payload bytes.
    pub fn payload_bytes(&self) -> usize {
        8 * self.k
    }

    /// Cells used: magic, length, payload, digest.
    pub fn cells_used(&self) -> usize {
        6 + self.k
    }

    /// `log2` of the memory size: one more cell than the program uses, so that an idle cycle has
    /// a cell nothing writes.
    pub fn log_cells(&self) -> usize {
        (self.cells_used() + 1).next_power_of_two().trailing_zeros() as usize
    }

    pub fn cells(&self) -> usize {
        1 << self.log_cells()
    }

    /// Cells the secret input fills: magic, length, the payload.
    pub fn input_cells(&self) -> usize {
        2 + self.k
    }

    pub fn vars(&self) -> usize {
        28 + self.k
    }

    /// Words of an input or output state: the variables, the clock, `ok`.
    pub fn io_words(&self) -> usize {
        self.vars() + 2
    }

    pub fn word_clock(&self) -> usize {
        self.vars()
    }

    pub fn word_ok(&self) -> usize {
        self.vars() + 1
    }

    /// `reqVar i`.
    pub fn req(&self, i: usize) -> usize {
        12 + i
    }

    /// `respVar k i`.
    pub fn resp(&self, i: usize) -> usize {
        22 + self.k + i
    }

    /// First cycle of the program's events (after the input cycles).
    fn first_event(&self) -> usize {
        self.input_cells()
    }

    /// First cycle of the call's reads.
    pub fn call_reads(&self) -> usize {
        self.first_event() + 2
    }

    /// First cycle of the call's writes.
    pub fn call_writes(&self) -> usize {
        self.call_reads() + self.k
    }

    /// First cycle of the loads of the digest buffer.
    pub fn digest_loads(&self) -> usize {
        self.call_writes() + 4
    }

    /// `log2` of the number of cycles.
    pub fn log_cycles(&self) -> usize {
        ((self.digest_loads() + 4).next_power_of_two().trailing_zeros() as usize).max(self.min_log_cycles)
    }

    pub fn cycles(&self) -> usize {
        1 << self.log_cycles()
    }

    /// SHA-256 blocks of the padded payload.
    pub fn blocks(&self) -> usize {
        (self.payload_bytes() + 9).div_ceil(64)
    }

    pub fn input_role(&self, word: usize) -> Input {
        match word {
            VAR_BASE => Input::Base,
            1..=4 => Input::Digest(word - VAR_DIGEST),
            w if w == self.resp(0) => Input::Response(self.first_event()),
            w if w == self.resp(1) => Input::Response(self.first_event() + 1),
            w if (self.resp(2)..self.resp(6)).contains(&w) => Input::Response(self.digest_loads() + w - self.resp(2)),
            w if w == self.word_ok() => Input::Ok,
            _ => Input::Zero,
        }
    }

    /// The event of every cycle.
    pub fn schedule(&self) -> Vec<Event> {
        let k = self.k;
        let mut s = vec![Event::Idle; self.cycles()];
        for (c, slot) in s.iter_mut().enumerate().take(self.input_cells()) {
            *slot = Event::Input(c);
        }
        s[self.first_event()] = Event::Load { request: self.req(0), cell: 0 };
        s[self.first_event() + 1] = Event::Load { request: self.req(1), cell: 1 };
        for i in 0..k {
            s[self.call_reads() + i] = Event::CallRead { request: self.req(2 + i), cell: 2 + i, word: i };
        }
        for j in 0..4 {
            s[self.call_writes() + j] = Event::CallWrite { request: self.req(2 + k + j), cell: 2 + k + j, word: j };
            s[self.digest_loads() + j] = Event::Load { request: self.req(6 + k + j), cell: 2 + k + j };
        }
        s
    }
}
