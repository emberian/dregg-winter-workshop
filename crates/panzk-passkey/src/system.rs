//! The passkey proof system: the glue program and its five calls on one committed bit table.
//!
//! **Coprocessors**, in the order the prover runs them:
//!
//! * `prog`: the glue program's binary gate table (`panzk-passkey-emit gates`, what
//!   `binary_compile_sound` speaks about), checked over `GF(2)`;
//! * `sha_cdj`, `sha_msg`, `sha_key`: the three SHA-256 calls ([`ShaCall`]), of the
//!   clientDataJSON, of `authData ‖ hash` (69 bytes) and of `COSE_Key ‖ blind` (109 bytes);
//! * `p256`: the ECDSA descriptor with the key and digest deferred ([`EcdsaCo`]);
//! * `cdj`: the clientDataJSON automaton with its word deferred ([`DfaCo`]);
//! * `ram`: Twist over the memory trace;
//! * the wiring, which is everything that connects them and every public bit.
//!
//! **Memory trace.** The first `inputCells` cycles write the secret input (authData, the
//! clientDataJSON, `COSE_Key ‖ blind`) into zeroed memory; then one cycle per event of the
//! program's schedule (`panzk-passkey-emit schedule`), in program order; then idle reads of a cell
//! nothing writes.
//!
//! **Wiring**, beyond each coprocessor's own (`ShaCall::wiring`, `EcdsaCo::wiring`,
//! `DfaCo::wiring`):
//!
//! * the program's input state: public words are constants (the statement's), a response
//!   variable is the value its load cycle reads, `ok` is 1 and everything else 0;
//! * its output state: `result = 0` and `ok = 1`; a request variable is its cycle's cell address
//!   above `base` (low three bits zero, then the cycle's address bits, then `base`'s); a store's
//!   value variable is what its cycle writes;
//! * a load or a call read is a read-only cycle (it writes back what it read, where it read it);
//!   an input cycle writes the cell its position names; an idle cycle reads the last cell;
//! * a call's input bytes are what its read cycles read and its output bytes what its write cycles
//!   write; the P-256 and automaton calls write the constant 1;
//! * the COSE_Key the P-256 call reads has the thirteen constant bytes of `es256Template`
//!   (`PanZk.Passkey.es256Key_iff`), and its coordinates are the key's `qx`, `qy`.
//!
//! This module authors no gate, no descriptor and no automaton; it does author the wiring, which
//! is tested, not proved (as in the slice).

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_piop::Witness;
use dsig_realcrypto::p256_ecdsa::U256;
use dsig_realcrypto::p256_ecdsa_circuit::Assignment;
use dsig_realcrypto::sha256::{CompressionTrace, sha256};
use dsig_spine::circuit::{CircuitCo, CircuitProof, CircuitTable, Wire};
use dsig_spine::piop::PiopSpineProof;
use dsig_spine::twist::{self, TwistCo};
use dsig_spine::wiring::{Wiring, WiringProof};
use dsig_spine::{Bits, Layout, SpineOpening, SpineProver, SpineVerifier};
use dsig_twist::{ColumnId, Cycle, Init, TwistProof, TwistWitness};

use crate::ecdsa::{self, EcdsaCo, NUMBER_BITS};
use crate::json::DfaCo;
use crate::schedule::{Event, Schedule};
use crate::sha::{ShaBackend, ShaCall, ShaProof};
use crate::statement::{AUTH_DATA_LEN, Assertion, COSE_KEY_LEN, Statement, le_words};

const PROTOCOL: &[u8] = b"panzk-passkey/v1";
const TARGET: BinTarget = BinTarget::Qrom128;

/// The coprocessor ids of `PanZk.Passkey.calls`.
pub const CALL_SHA_CDJ: usize = 0;
pub const CALL_SHA_MSG: usize = 1;
pub const CALL_SHA_KEY: usize = 2;
pub const CALL_P256: usize = 3;
pub const CALL_JSON: usize = 4;
pub const MSG_LEN: usize = AUTH_DATA_LEN + 32;
pub const KEY_LEN: usize = COSE_KEY_LEN + 32;
/// `es256Template`'s constant bytes: `(offset, byte)`.
pub const COSE_CONSTANTS: [(usize, u8); 13] = [
    (0, 0xA5), (1, 0x01), (2, 0x02), (3, 0x03), (4, 0x26), (5, 0x20), (6, 0x01), (7, 0x21), (8, 0x58), (9, 0x20),
    (42, 0x22), (43, 0x58), (44, 0x20),
];
pub const COSE_X: usize = 10;
pub const COSE_Y: usize = 45;

/// The public words of the program's input state for `stmt`: `(variable, value)`.
pub fn public_words(sched: &Schedule, stmt: &Statement) -> Vec<(usize, u64)> {
    let v = sched.vars;
    let mut out = vec![(v.base, stmt.base), (v.stored, stmt.stored_sign_count as u64), (v.require_uv, stmt.require_uv as u64), (v.result, 0)];
    out.extend(le_words(&stmt.rp_id_hash(), 4).into_iter().enumerate().map(|(i, w)| (v.rp_id_hash + i, w)));
    out.extend(le_words(&stmt.key_commitment, 4).into_iter().enumerate().map(|(i, w)| (v.key_commitment + i, w)));
    out.extend(le_words(&stmt.prefix(), sched.shape.pw).into_iter().enumerate().map(|(i, w)| (v.prefix + i, w)));
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PasskeyError {
    Artifact(String),
    /// The assertion does not fit the statement's shape, or no honest run exists for it.
    Witness(String),
    Prove(String),
    Rejected { coprocessor: &'static str, reason: String },
    Opening(String),
}

/// What a verifier checks. [`System::checks`] is the real set; the teeth weaken one part each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checks {
    pub wiring: Wiring,
    pub prog: bool,
    pub ram: bool,
    pub p256: bool,
    pub cdj: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PasskeyProof {
    pub opening: SpineOpening,
    pub prog: Option<CircuitProof>,
    pub sha: [Vec<ShaProof>; 3],
    pub p256: Option<PiopSpineProof>,
    pub cdj: Option<PiopSpineProof>,
    pub ram: Option<TwistProof>,
    pub wiring: WiringProof,
}

impl PasskeyProof {
    /// `(total, [opening, prog, sha, p256, cdj, ram, wiring])` in bytes.
    pub fn byte_len(&self) -> (usize, [usize; 7]) {
        let parts = [
            self.opening.byte_len(),
            self.prog.as_ref().map_or(0, CircuitProof::byte_len),
            self.sha.iter().flatten().map(ShaProof::byte_len).sum(),
            self.p256.as_ref().map_or(0, PiopSpineProof::byte_len),
            self.cdj.as_ref().map_or(0, PiopSpineProof::byte_len),
            self.ram.as_ref().map_or(0, |p| p.to_bytes().len()),
            self.wiring.byte_len(),
        ];
        (parts.iter().sum(), parts)
    }
}

/// Wall-clock time of each phase of the prover.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Timings {
    pub witness: std::time::Duration,
    pub commit: std::time::Duration,
    pub prog: std::time::Duration,
    pub sha: std::time::Duration,
    pub p256: std::time::Duration,
    pub cdj: std::time::Duration,
    pub ram: std::time::Duration,
    pub wiring: std::time::Duration,
    pub open: std::time::Duration,
}

/// Everything about an honest or forged run that goes into the table.
#[derive(Clone)]
pub struct Run {
    pub trace: TwistWitness,
    pub wires: Vec<bool>,
    pub sha: [Vec<CompressionTrace>; 3],
    pub p256: Assignment,
    pub cdj: Vec<u8>,
}

/// Everything fixed by the shape: the program, the coprocessors, the layout.
pub struct System {
    sched: Schedule,
    /// Per call, the cycle of each cell it reads, and of each word it writes, in order.
    read_cycles: [Vec<usize>; 5],
    write_cycles: [Vec<usize>; 5],
    circuit: CircuitTable,
    sha: [ShaCall; 3],
    ecdsa: EcdsaCo,
    dfa: DfaCo,
    ram: TwistCo,
    layout: Layout,
    log_cells: usize,
}

impl System {
    /// The system of a glue program (its gate table and schedule) and an automaton, with the
    /// `F_p` SHA-256 backend.
    pub fn new(schedule: &str, gates: &str, dfa: DfaCo) -> Result<Self, PasskeyError> {
        Self::with_sha(schedule, gates, dfa, ShaBackend::Fp)
    }

    /// [`System::new`] with the SHA-256 backend given.
    pub fn with_sha(schedule: &str, gates: &str, dfa: DfaCo, backend: ShaBackend) -> Result<Self, PasskeyError> {
        Self::with_backends(schedule, gates, dfa, backend, ecdsa::Variant::Bits13)
    }

    /// [`System::with_sha`] with the P-256 descriptor variant given.
    pub fn with_backends(schedule: &str, gates: &str, dfa: DfaCo, backend: ShaBackend, p256: ecdsa::Variant) -> Result<Self, PasskeyError> {
        let art = PasskeyError::Artifact;
        let sched = Schedule::parse(schedule).map_err(art)?;
        let sh = sched.shape;
        let circuit = CircuitTable::parse(gates).map_err(|e| art(format!("{e:?}")))?;
        let io = sh.nvars + 2;
        if circuit.inputs() != 64 * io || circuit.outputs() != 64 * io {
            return Err(art("the gate table does not have the schedule's interface".into()));
        }
        // `PanZk.Passkey.dfaAnswer`, the answer the chain theorem assumes, runs the automaton on 256
        // symbols.
        if dfa.rows() != 256 {
            return Err(art(format!("the automaton reads {} symbols, the chain's answer 256", dfa.rows())));
        }
        if sh.cdj_len > dfa.rows() {
            return Err(art(format!("a clientDataJSON of {} bytes, the automaton takes {}", sh.cdj_len, dfa.rows())));
        }
        let sha = [
            ShaCall::new("sha_cdj", sh.cdj_len, backend).map_err(art)?,
            ShaCall::new("sha_msg", MSG_LEN, backend).map_err(art)?,
            ShaCall::new("sha_key", KEY_LEN, backend).map_err(art)?,
        ];
        let ecdsa = EcdsaCo::new_variant("p256", p256).map_err(|e| art(format!("{e:?}")))?;
        let log_cells = (sh.cells_used + 1).next_power_of_two().trailing_zeros() as usize;
        let cycles = sh.input_cells + sched.events.len();
        let log_cycles = cycles.next_power_of_two().trailing_zeros() as usize;
        let params = twist::params(log_cells, log_cycles).map_err(|e| art(format!("{e:?}")))?;
        let ram_names: Vec<(String, usize)> = twist::segments(&params).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
        let mut specs = vec![("prog", circuit.segment_vars())];
        for s in &sha {
            specs.extend(s.segments());
        }
        specs.extend(ecdsa.segments());
        specs.extend(dfa.segments());
        specs.extend(ram_names.iter().map(|(n, v)| (n.as_str(), *v)));
        let layout = Layout::new(&specs).map_err(|e| art(format!("{e:?}")))?;
        let ram = TwistCo::new(&layout, "ram", params, Init::Zero).map_err(|e| art(format!("{e:?}")))?;
        let input = sh.input_cells;
        let read_cycles: [Vec<usize>; 5] = core::array::from_fn(|f| sched.reads(f).iter().map(|(i, _)| input + i).collect());
        let mut write_cycles: [Vec<usize>; 5] = Default::default();
        for (f, slot) in write_cycles.iter_mut().enumerate() {
            let mut ws = sched.writes(f);
            ws.sort_by_key(|(_, e)| if let Event::Write { word, .. } = *e { word } else { usize::MAX });
            for (k, (i, e)) in ws.iter().enumerate() {
                if !matches!(e, Event::Write { word, .. } if *word == k) {
                    return Err(art(format!("call {f} does not write its output words in order")));
                }
                slot.push(input + i);
            }
        }
        Ok(Self { sched, read_cycles, write_cycles, circuit, sha, ecdsa, dfa, ram, layout, log_cells })
    }

    pub fn schedule(&self) -> &Schedule {
        &self.sched
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn gates(&self) -> usize {
        self.circuit.rows().len()
    }

    pub fn cells(&self) -> usize {
        1 << self.log_cells
    }

    fn cycles(&self) -> usize {
        1 << self.ram.params.log_t
    }

    fn io(&self) -> usize {
        self.sched.shape.nvars + 2
    }

    fn prog(&self) -> CircuitCo<'_> {
        CircuitCo::new(&self.layout, "prog", &self.circuit).expect("the layout has the circuit's segment")
    }

    /// The memory cycle of event `i`.
    fn cycle(&self, i: usize) -> usize {
        self.sched.shape.input_cells + i
    }

    pub fn input_bit(&self, word: usize, bit: usize) -> usize {
        self.prog().position(&self.layout, Wire::O, 64 * word + bit)
    }

    pub fn output_bit(&self, word: usize, bit: usize) -> usize {
        let first = self.gates() - 64 * self.io();
        self.prog().position(&self.layout, Wire::O, first + 64 * word + bit)
    }

    pub fn ram_bit(&self, column: ColumnId, cycle: usize, bit: usize) -> usize {
        self.ram.position(&self.layout, column, cycle, bit)
    }

    /// Table position of bit `j` of byte `d` of what call `f` reads.
    pub fn call_input_bit(&self, f: usize, d: usize, j: usize) -> usize {
        self.ram_bit(ColumnId::Rv, self.read_cycles[f][d / 8], 8 * (d % 8) + j)
    }

    /// Table position of bit `bit` of column `column` of the ECDSA descriptor's table `table` at
    /// `row`.
    pub fn p256_bit(&self, table: &str, column: &str, bit: usize, row: usize) -> usize {
        self.ecdsa.map().position(&self.layout, table, column, bit, row).expect("a column of the ECDSA descriptor")
    }

    /// Table position of bit `j` of the automaton's symbol `r`.
    pub fn dfa_symbol_bit(&self, r: usize, j: usize) -> usize {
        self.dfa.symbol_bit(&self.layout, r, j).expect("a symbol of the automaton")
    }

    /// Whether the automaton accepts `word` padded with zeros.
    pub fn automaton_accepts(&self, word: &[u8]) -> bool {
        self.dfa.accepts(word).expect("a total automaton")
    }

    /// The memory cycles of call `f`'s reads, in order.
    pub fn call_read_cycles(&self, f: usize) -> &[usize] {
        &self.read_cycles[f]
    }

    /// Table position of bit `j` of byte `d` of what call `f` writes.
    pub fn call_output_bit(&self, f: usize, d: usize, j: usize) -> usize {
        self.ram_bit(ColumnId::Wv, self.write_cycles[f][d / 8], 8 * (d % 8) + j)
    }

    /// The public words of the program's input state: `(variable, value)`.
    pub fn public_words(&self, stmt: &Statement) -> Vec<(usize, u64)> {
        public_words(&self.sched, stmt)
    }

    /// The load event whose response variable is `var`.
    fn load_of_response(&self, var: usize) -> Option<usize> {
        self.sched.events.iter().position(|e| matches!(e, Event::Load { r, .. } if *r == var))
    }

    fn check_statement(&self, stmt: &Statement) -> Result<(), PasskeyError> {
        let sh = self.sched.shape;
        let bad = |s: &str| Err(PasskeyError::Rejected { coprocessor: "statement", reason: s.into() });
        if stmt.cdj_len != sh.cdj_len {
            return bad("the clientDataJSON length is not the program's");
        }
        if stmt.prefix().len() != sh.prefix_len {
            return bad("the challenge and origin do not give the program's prefix length");
        }
        // `glue_sound`'s `hlt`: the byte after the prefix and the last byte are clientDataJSON bytes.
        if sh.prefix_len >= sh.cdj_len {
            return bad("the clientDataJSON is not longer than the prefix");
        }
        // `glue_sound`'s `hlens`: SHA-256 is defined on messages below 2^61 bytes.
        if stmt.rp_id.len() as u128 >= 1 << 61 || sh.cdj_len as u128 >= 1 << 61 {
            return bad("the RP ID or the clientDataJSON is too long for SHA-256");
        }
        if !stmt.base.is_multiple_of(8 * self.cells() as u64) {
            return bad("base is not a multiple of the memory size");
        }
        Ok(())
    }

    /// Every copy and constant constraint of the statement.
    pub fn wiring(&self, stmt: &Statement) -> Result<Wiring, PasskeyError> {
        let sh = self.sched.shape;
        let lc = self.log_cells;
        let mut w = Wiring::default();
        self.prog().copies(&self.layout, &mut w);

        // The program's input state.
        let public = self.public_words(stmt);
        for word in 0..self.io() {
            let p = self.input_bit(word, 0);
            if let Some(&(_, value)) = public.iter().find(|(v, _)| *v == word) {
                w.fix_word(p, value, 64);
            } else if word == sh.nvars + 1 {
                w.fix_word(p, 1, 64);
            } else if let Some(i) = self.load_of_response(word) {
                w.equal_run(p, self.ram_bit(ColumnId::Rv, self.cycle(i), 0), 64);
            } else {
                w.fix_word(p, 0, 64);
            }
        }
        // The program's output state.
        w.fix_word(self.output_bit(self.sched.vars.result, 0), 0, 64);
        w.fix_word(self.output_bit(sh.nvars + 1, 0), 1, 64);

        // Input cycles write the cell their position names.
        for c in 0..sh.input_cells {
            for b in 0..lc {
                w.fix(self.ram_bit(ColumnId::Wa(b), c, 0), (c >> b) & 1 == 1);
            }
        }
        // Events.
        for (i, e) in self.sched.events.iter().enumerate() {
            let c = self.cycle(i);
            let q = self.output_bit(e.request(), 0);
            w.fix_word(q, 0, 3);
            w.fix_word(q + 3 + lc, stmt.base >> (3 + lc), 64 - 3 - lc);
            for b in 0..lc {
                w.equal(q + 3 + b, self.ram_bit(ColumnId::Wa(b), c, 0));
            }
            match *e {
                Event::Load { .. } | Event::Read { .. } => {
                    for b in 0..lc {
                        w.equal(self.ram_bit(ColumnId::Ra(b), c, 0), self.ram_bit(ColumnId::Wa(b), c, 0));
                    }
                    w.equal_run(self.ram_bit(ColumnId::Rv, c, 0), self.ram_bit(ColumnId::Wv, c, 0), 64);
                }
                Event::Store { qv, .. } => w.equal_run(self.output_bit(qv, 0), self.ram_bit(ColumnId::Wv, c, 0), 64),
                Event::Write { f: CALL_P256 | CALL_JSON, .. } => w.fix_word(self.ram_bit(ColumnId::Wv, c, 0), 1, 64),
                Event::Write { .. } => {}
            }
        }
        // Idle cycles read the last cell, which nothing writes.
        for c in self.cycle(self.sched.events.len())..self.cycles() {
            for b in 0..lc {
                w.fix(self.ram_bit(ColumnId::Ra(b), c, 0), true);
                w.equal(self.ram_bit(ColumnId::Ra(b), c, 0), self.ram_bit(ColumnId::Wa(b), c, 0));
            }
            w.equal_run(self.ram_bit(ColumnId::Rv, c, 0), self.ram_bit(ColumnId::Wv, c, 0), 64);
        }

        // The SHA-256 calls.
        for (k, call) in self.sha.iter().enumerate() {
            let f = [CALL_SHA_CDJ, CALL_SHA_MSG, CALL_SHA_KEY][k];
            call.wiring(&self.layout, &mut w, |d, j| self.call_input_bit(f, d, j), |d, j| self.call_output_bit(f, d, j));
        }
        // The P-256 call: COSE_Key (cells 0 .. 10 of its reads), then `e` (cells 10 .. 14).
        for (off, byte) in COSE_CONSTANTS {
            for j in 0..8 {
                w.fix(self.call_input_bit(CALL_P256, off, j), (byte >> j) & 1 == 1);
            }
        }
        let be = |first: usize| -> [usize; NUMBER_BITS] {
            let bytes: [[usize; 8]; 32] = core::array::from_fn(|k| core::array::from_fn(|j| self.call_input_bit(CALL_P256, first + k, j)));
            ecdsa::number_bits_of_be_bytes(&bytes)
        };
        self.ecdsa
            .wiring(&self.layout, &mut w, &be(COSE_X), &be(COSE_Y), &be(80))
            .map_err(|e| PasskeyError::Artifact(format!("{e:?}")))?;
        // The automaton reads the clientDataJSON.
        self.dfa
            .wiring(&self.layout, &mut w, sh.cdj_len, |r, j| self.call_input_bit(CALL_JSON, r, j))
            .map_err(PasskeyError::Artifact)?;
        Ok(w)
    }

    pub fn checks(&self, stmt: &Statement) -> Result<Checks, PasskeyError> {
        Ok(Checks { wiring: self.wiring(stmt)?, prog: true, ram: true, p256: true, cdj: true })
    }

    /// The secret input cells.
    fn input_words(&self, a: &Assertion) -> Vec<u64> {
        let sh = self.sched.shape;
        let mut key = a.cose_key.clone();
        key.extend_from_slice(&a.blind);
        let mut words = le_words(&a.auth_data, 5);
        words.extend(le_words(&a.client_data_json, sh.cdj_cells));
        words.extend(le_words(&key, 14));
        words
    }

    /// The bytes call `f` reads from memory `mem`.
    fn call_bytes(&self, f: usize, mem: &[u64], len: usize) -> Vec<u8> {
        let mut out: Vec<u8> = self.sched.reads(f).iter().flat_map(|(_, e)| mem[e.cell()].to_le_bytes()).collect();
        out.truncate(len);
        out
    }

    /// The memory trace for the input `a` and the values the program stores (in schedule order).
    fn trace_with(&self, a: &Assertion, stores: &[u64]) -> Result<TwistWitness, PasskeyError> {
        let sh = self.sched.shape;
        let mut mem = vec![0u64; self.cells()];
        let mut cycles = Vec::with_capacity(self.cycles());
        for (c, v) in self.input_words(a).into_iter().enumerate() {
            mem[c] = v;
            cycles.push(Cycle { ra: c as u32, wa: c as u32, wv: v });
        }
        let mut stores = stores.iter();
        let mut outputs: [Vec<u64>; 5] = Default::default();
        for e in &self.sched.events {
            let cell = e.cell();
            let wv = match *e {
                Event::Load { .. } | Event::Read { .. } => mem[cell],
                Event::Store { .. } => *stores.next().ok_or_else(|| PasskeyError::Witness("a store value per store".into()))?,
                Event::Write { f, word, .. } => {
                    if word == 0 {
                        outputs[f] = match f {
                            CALL_SHA_CDJ => le_words(&sha256(&self.call_bytes(f, &mem, sh.cdj_len)), 4),
                            CALL_SHA_MSG => le_words(&sha256(&self.call_bytes(f, &mem, MSG_LEN)), 4),
                            CALL_SHA_KEY => le_words(&sha256(&self.call_bytes(f, &mem, KEY_LEN)), 4),
                            _ => vec![1],
                        };
                    }
                    outputs[f][word]
                }
            };
            mem[cell] = wv;
            cycles.push(Cycle { ra: cell as u32, wa: cell as u32, wv });
        }
        while cycles.len() < self.cycles() {
            let last = (self.cells() - 1) as u32;
            cycles.push(Cycle { ra: last, wa: last, wv: 0 });
        }
        TwistWitness::execute(&self.ram.params, &self.ram.init, &cycles).map(|(w, _)| w).map_err(|e| PasskeyError::Witness(format!("{e:?}")))
    }

    /// The program's input state on a trace: the statement's words, the responses, `ok = 1`.
    pub fn input_state(&self, stmt: &Statement, trace: &TwistWitness) -> Vec<u64> {
        let sh = self.sched.shape;
        let mut words = vec![0u64; self.io()];
        for (v, value) in self.public_words(stmt) {
            words[v] = value;
        }
        for (i, e) in self.sched.events.iter().enumerate() {
            if let Event::Load { r, .. } = *e {
                words[r] = trace.rv[self.cycle(i)];
            }
        }
        words[sh.nvars + 1] = 1;
        words
    }

    /// The program's wires on an input state: the gate table run forward.
    pub fn wires(&self, input: &[u64]) -> Vec<bool> {
        let bits: Vec<bool> = (0..64 * input.len()).map(|i| (input[i / 64] >> (i % 64)) & 1 == 1).collect();
        self.circuit.eval(&bits)
    }

    pub fn output_state(&self, wires: &[bool]) -> Vec<u64> {
        let first = self.gates() - 64 * self.io();
        (0..self.io()).map(|w| (0..64).fold(0u64, |acc, b| acc | ((wires[first + 64 * w + b] as u64) << b))).collect()
    }

    /// The honest run on `a`: the memory trace, the program's wires, the compressions, the ECDSA
    /// assignment and the automaton's word. Fails if `a` has the wrong shape or its signature does
    /// not verify; it does not check the glue's result (the wiring does).
    pub fn run(&self, stmt: &Statement, a: &Assertion) -> Result<Run, PasskeyError> {
        self.run_with(stmt, a, None)
    }

    /// [`System::run`] with the ECDSA assignment given instead of computed from the key and digest
    /// the memory holds: how a forgery puts another key's or message's signature on the table.
    pub fn run_with(&self, stmt: &Statement, a: &Assertion, p256: Option<Assignment>) -> Result<Run, PasskeyError> {
        let wit = |s: String| PasskeyError::Witness(s);
        let sh = self.sched.shape;
        if a.auth_data.len() != AUTH_DATA_LEN || a.cose_key.len() != COSE_KEY_LEN || a.client_data_json.len() != sh.cdj_len {
            return Err(wit("the assertion does not have the program's shape".into()));
        }
        // Responses do not depend on what the program stores (it loads none of the cells it
        // stores), so a first trace with zero stores gives the program's input, whose run gives
        // the stores.
        let stores_of = |trace: &TwistWitness| -> Vec<u64> {
            let out = self.output_state(&self.wires(&self.input_state(stmt, trace)));
            self.sched.events.iter().filter_map(|e| if let Event::Store { qv, .. } = *e { Some(out[qv]) } else { None }).collect()
        };
        let n_stores = self.sched.events.iter().filter(|e| matches!(e, Event::Store { .. })).count();
        let first = self.trace_with(a, &vec![0; n_stores])?;
        let stores = stores_of(&first);
        let trace = self.trace_with(a, &stores)?;
        if stores_of(&trace) != stores {
            return Err(wit("the program's stores depend on what it stores".into()));
        }
        let wires = self.wires(&self.input_state(stmt, &trace));
        // The final memory holds every call's input.
        let mut mem = vec![0u64; self.cells()];
        for c in 0..self.cycles() {
            mem[trace.wa[c] as usize] = trace.wv[c];
        }
        let sha = [
            self.sha[0].compressions(&self.call_bytes(CALL_SHA_CDJ, &mem, sh.cdj_len)).map_err(wit)?,
            self.sha[1].compressions(&self.call_bytes(CALL_SHA_MSG, &mem, MSG_LEN)).map_err(wit)?,
            self.sha[2].compressions(&self.call_bytes(CALL_SHA_KEY, &mem, KEY_LEN)).map_err(wit)?,
        ];
        let p256 = match p256 {
            Some(given) => given,
            None => {
                let p256_in = self.call_bytes(CALL_P256, &mem, 80 + 32);
                let num = |b: &[u8]| U256::from_be_bytes(b.try_into().expect("32 bytes"));
                ecdsa::assign_variant(
                    self.ecdsa.variant(),
                    &num(&p256_in[COSE_X..COSE_X + 32]),
                    &num(&p256_in[COSE_Y..COSE_Y + 32]),
                    &num(&p256_in[80..112]),
                    &num(&a.sig_r),
                    &num(&a.sig_s),
                )
                .map_err(|e| wit(format!("{e:?}")))?
            }
        };
        let cdj = self.call_bytes(CALL_JSON, &mem, sh.cdj_len);
        Ok(Run { trace, wires, sha, p256, cdj })
    }

    /// The committed table of a run, honest or not.
    pub fn table(&self, run: &Run) -> Result<Vec<u64>, PasskeyError> {
        let fail = PasskeyError::Prove;
        let mut words = vec![0u64; self.layout.words()];
        self.prog().fill(&self.layout, &run.wires, &mut words);
        for (call, ct) in self.sha.iter().zip(&run.sha) {
            call.fill(&self.layout, ct, &mut words).map_err(fail)?;
        }
        self.ecdsa.fill(&self.layout, &run.p256, &mut words).map_err(|e| fail(format!("{e:?}")))?;
        self.dfa.fill(&self.layout, &self.dfa.witness(&run.cdj).map_err(fail)?, &mut words).map_err(fail)?;
        self.ram.fill(&self.layout, &run.trace, &mut words).map_err(|e| fail(format!("{e:?}")))?;
        Ok(words)
    }

    pub fn wiring_holds(&self, checks: &Checks, words: &[u64]) -> bool {
        checks.wiring.holds(&Bits { layout: &self.layout, words })
    }

    /// Prove `stmt` for the honest run on `a`. If the glue does not accept (a wrong field, counter,
    /// prefix or commitment), or the automaton rejects the clientDataJSON, there is nothing to prove
    /// and this returns [`PasskeyError::Witness`].
    pub fn prove(&self, stmt: &Statement, a: &Assertion, seed: [u8; 32]) -> Result<(PasskeyProof, Timings), PasskeyError> {
        self.check_statement(stmt)?;
        let clock = std::time::Instant::now();
        let run = self.run(stmt, a)?;
        if !self.dfa.accepts(&run.cdj).map_err(PasskeyError::Witness)? {
            return Err(PasskeyError::Witness("the clientDataJSON automaton rejects".into()));
        }
        let words = self.table(&run)?;
        let checks = self.checks(stmt)?;
        if !self.wiring_holds(&checks, &words) {
            return Err(PasskeyError::Witness("the program does not accept this assertion for this statement".into()));
        }
        let witness = clock.elapsed();
        let (proof, mut t) = self.prove_table(stmt, &run, words, &checks, seed)?;
        t.witness = witness;
        Ok((proof, t))
    }

    /// Run the provers on any table and run. A table that does not satisfy the relations gives an
    /// error or a proof that the verifier with the same `checks` rejects.
    pub fn prove_table(&self, stmt: &Statement, run: &Run, words: Vec<u64>, checks: &Checks, seed: [u8; 32]) -> Result<(PasskeyProof, Timings), PasskeyError> {
        let fail = |e: String| PasskeyError::Prove(e);
        let mut times = Timings::default();
        let mut clock = std::time::Instant::now();
        let mut lap = |slot: &mut std::time::Duration| {
            *slot = clock.elapsed();
            clock = std::time::Instant::now();
        };
        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL);
        let p256_witness: Witness<'static> = self.ecdsa.witness_of(&run.p256);
        let cdj_witness = self.dfa.witness(&run.cdj).map_err(fail)?;
        let mut p = SpineProver::commit(self.layout.clone(), words, TARGET, &statement_bytes(stmt), &mut t).map_err(|e| fail(format!("{e:?}")))?;
        lap(&mut times.commit);
        let prog = if checks.prog { Some(p.run(&self.prog(), &mut rng, &mut t).map_err(|e| fail(format!("prog: {e:?}")))?) } else { None };
        lap(&mut times.prog);
        let mut sha: [Vec<ShaProof>; 3] = Default::default();
        for (k, call) in self.sha.iter().enumerate() {
            sha[k] = call.prove(&mut p, &run.sha[k], &mut rng, &mut t).map_err(|e| fail(format!("sha: {e}")))?;
        }
        lap(&mut times.sha);
        let p256 = if checks.p256 {
            Some(p.run(&self.ecdsa.prover(&p256_witness), &mut rng, &mut t).map_err(|e| fail(format!("p256: {e:?}")))?)
        } else {
            None
        };
        lap(&mut times.p256);
        let cdj = if checks.cdj { Some(p.run(&self.dfa.prover(&cdj_witness), &mut rng, &mut t).map_err(|e| fail(format!("cdj: {e:?}")))?) } else { None };
        lap(&mut times.cdj);
        let ram = if checks.ram { Some(p.run(&self.ram, &mut rng, &mut t).map_err(|e| fail(format!("ram: {e:?}")))?) } else { None };
        lap(&mut times.ram);
        let wiring = p.run(&checks.wiring, &mut rng, &mut t).map_err(|e| fail(format!("wiring: {e:?}")))?;
        lap(&mut times.wiring);
        let opening = p.open(&mut t).map_err(|e| fail(format!("{e:?}")))?;
        lap(&mut times.open);
        Ok((PasskeyProof { opening, prog, sha, p256, cdj, ram, wiring }, times))
    }

    pub fn verify(&self, stmt: &Statement, proof: &PasskeyProof) -> Result<(), PasskeyError> {
        self.verify_with(stmt, proof, &self.checks(stmt)?)
    }

    pub fn verify_with(&self, stmt: &Statement, proof: &PasskeyProof, checks: &Checks) -> Result<(), PasskeyError> {
        self.check_statement(stmt)?;
        let rejected = |coprocessor: &'static str| move |reason: String| PasskeyError::Rejected { coprocessor, reason };
        let presence = |coprocessor: &'static str| PasskeyError::Rejected { coprocessor, reason: "proof presence".into() };
        let mut t = BinTranscript::new(PROTOCOL);
        let mut v = SpineVerifier::new(self.layout.clone(), &proof.opening.commitment, TARGET, &statement_bytes(stmt), &mut t)
            .map_err(|e| PasskeyError::Opening(format!("{e:?}")))?;
        match (checks.prog, &proof.prog) {
            (true, Some(pr)) => v.run(&self.prog(), pr, &mut t).map_err(|e| rejected("prog")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(presence("prog")),
        }
        for (call, sp) in self.sha.iter().zip(&proof.sha) {
            call.verify(&mut v, sp, &mut t).map_err(rejected("sha"))?;
        }
        let p256_public = self.ecdsa.public_of();
        match (checks.p256, &proof.p256) {
            (true, Some(pr)) => v.run(&self.ecdsa.verifier(&p256_public), pr, &mut t).map_err(|e| rejected("p256")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(presence("p256")),
        }
        let cdj_public = self.dfa.public();
        match (checks.cdj, &proof.cdj) {
            (true, Some(pr)) => v.run(&self.dfa.verifier(&cdj_public), pr, &mut t).map_err(|e| rejected("cdj")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(presence("cdj")),
        }
        match (checks.ram, &proof.ram) {
            (true, Some(pr)) => v.run(&self.ram, pr, &mut t).map_err(|e| rejected("ram")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(presence("ram")),
        }
        v.run(&checks.wiring, &proof.wiring, &mut t).map_err(|e| rejected("wiring")(format!("{e:?}")))?;
        v.finish(&proof.opening.pcs, &mut t).map_err(|e| PasskeyError::Opening(format!("{e:?}")))
    }
}

/// Every public value, absorbed before the first challenge.
fn statement_bytes(stmt: &Statement) -> Vec<u8> {
    let mut out = b"panzk-passkey statement".to_vec();
    out.extend_from_slice(&stmt.base.to_le_bytes());
    for field in [&stmt.rp_id, &stmt.challenge, stmt.origin.as_bytes().to_vec().as_ref()] {
        out.extend_from_slice(&(field.len() as u64).to_le_bytes());
        out.extend_from_slice(field);
    }
    out.extend_from_slice(&stmt.stored_sign_count.to_le_bytes());
    out.push(stmt.require_uv as u8);
    out.extend_from_slice(&stmt.key_commitment);
    out.extend_from_slice(&(stmt.cdj_len as u64).to_le_bytes());
    out
}
