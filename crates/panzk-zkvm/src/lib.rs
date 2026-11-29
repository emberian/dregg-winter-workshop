//! The vertical slice of the semantic zkVM (`docs/SEMANTIC_ZKVM.md`).
//!
//! **Program.** `PanZk.Zkvm.sliceK k`, a Pancake function that reads a fixed-format message from
//! `Ram`,
//!
//! ```text
//! cell 0              magic            u64, "panzkv01"
//! cell 1              payload length   u64, must be 8 k
//! cells 2 .. 2 + k    payload          8 k bytes
//! cells 2 + k .. 6 + k digest buffer   32 bytes, written by the call
//! ```
//!
//! calls `@sha256` on the payload with the digest buffer as output, loads the four digest words
//! and returns `0` iff the magic, the length and the digest match (the digest against four
//! `pub` words). Payload sizes with embedded gate tables: 32, 64 and 128 bytes.
//!
//! **Statement.** For public `base` and `digest`: there is a message whose magic and length are
//! right and whose payload hashes to `digest`. The message is secret.
//!
//! **Proof.** One `BinPcs` bit table ([`dsig_spine`]) with these coprocessors:
//!
//! * `prog`: the boolean circuit the verified compiler (`lean/PanZk/Compile`) produces for the
//!   function with its effects externalized, as the binary gate table
//!   (`PanZk.Zkvm.BinaryCircuit`, emitted by `panzk-zkvm-emit gates`), checked over `GF(2)` by
//!   [`dsig_spine::circuit`]. Every load is a *request* variable holding the address and a
//!   *response* variable holding the value; the call is `k + 4` request variables. The program's
//!   input and output state are the wires of the circuit's input and output rows.
//! * `sha{b}`: one pinned SHA-256 compression descriptor of `dsig-realcrypto` per block of the
//!   padded payload, with `H_out` (and, after the first block, `H_in`) deferred to the table.
//! * `ram`: Twist. The first `k + 2` cycles write the message into zeroed memory (the secret
//!   input), then one cycle per event of the program, in program order.
//! * wiring: a response variable is the read value of its cycle; a request variable's cell bits
//!   are the cycle's address bits and its other bits are those of `base`; the message schedule
//!   of each compression is the payload bytes the call's cycles read, or the padding; each
//!   block's `H_in` is the previous block's `H_out`; the last `H_out` is the bytes the call's
//!   cycles write; every `pub` bit is a constant; and every gate's operands are the wires it
//!   names.
//!
//! This crate authors no gates: the gate table and the SHA-256 descriptor come from Lean. It does
//! author the wiring ([`System::wiring`]), which is the statement's connection of the parts and
//! is tested, not proved. What the gate table means is `binary_compile_sound`; what `sha` means is
//! `Dsig.Emit.RealCrypto.Sound.sha256Compress_sound`. The program's wires are computed here, by
//! running the gate table forward on the input state ([`System::wires`]), for any message.

#![deny(warnings)]

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{CompressionTrace, H0, hash_trace, pad};
use dsig_realcrypto::sha256_circuit::{FIN_ROW, Sha256Circuit, TABLE as SHA_TABLE};
use dsig_spine::circuit::{CircuitCo, CircuitProof, CircuitTable, Wire};
use dsig_spine::piop::{PiopMap, PiopProver, PiopSpineProof, PiopVerifier};
use dsig_spine::twist::{self, TwistCo};
use dsig_spine::wiring::{Wiring, WiringProof};
use dsig_spine::{Layout, SpineOpening, SpineProver, SpineVerifier};
use dsig_twist::{ColumnId, Cycle, Init, TwistProof, TwistWitness};

pub mod program;

use program::*;

const PROTOCOL: &[u8] = b"panzk-zkvm/sha-msg/v1";
const TARGET: BinTarget = BinTarget::Qrom128;

/// The columns of a `.wit` file written by `panzk-emit`, in order.
const WIT_COLUMNS: [&str; 6] = ["pub", "o", "x", "y", "mx", "my"];

/// The public statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Statement {
    /// Address of cell 0. A multiple of the memory size in bytes.
    pub base: u64,
    pub digest: [u8; 32],
}

/// The secret message, as the first `k + 2` words of memory before the program runs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Message {
    pub magic: u64,
    pub length: u64,
    /// `8 k` bytes.
    pub payload: Vec<u8>,
}

impl Message {
    pub fn well_formed(payload: &[u8]) -> Self {
        Self { magic: MAGIC, length: payload.len() as u64, payload: payload.to_vec() }
    }

    fn words(&self) -> Vec<u64> {
        let mut w = vec![self.magic, self.length];
        w.extend(le_words(&self.payload));
        w
    }
}

/// Little-endian words of a byte array whose length is a multiple of 8: how Pancake memory
/// holds it.
pub fn le_words(bytes: &[u8]) -> Vec<u64> {
    assert!(bytes.len().is_multiple_of(8), "whole words");
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// The columns of a `.wit` file written by the Lean emitter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Columns {
    pub rows: usize,
    pub gates: usize,
    pub inputs: usize,
    pub outputs: usize,
    /// `pub`, then `o, x, y, mx, my`.
    pub columns: Vec<Vec<u64>>,
}

/// Parse a `.wit` file: `rows N gates G inputs I outputs O`, then one line per column.
pub fn parse_columns(text: &str) -> Result<Columns, String> {
    let mut lines = text.lines();
    let count = |v: &str| v.parse::<usize>().map_err(|e| e.to_string());
    let (rows, gates, inputs, outputs) = match lines.next().map(|l| l.split_whitespace().collect::<Vec<_>>()).as_deref() {
        Some(["rows", n, "gates", g, "inputs", i, "outputs", o]) => (count(n)?, count(g)?, count(i)?, count(o)?),
        _ => return Err("the first line must be `rows N gates G inputs I outputs O`".into()),
    };
    if gates > rows || inputs + outputs > gates {
        return Err("inconsistent header counts".into());
    }
    let mut columns = Vec::new();
    for name in WIT_COLUMNS {
        let line = lines.next().ok_or_else(|| format!("missing column {name}"))?;
        let mut fields = line.split_whitespace();
        if fields.next() != Some(name) {
            return Err(format!("expected column {name}"));
        }
        let values = fields.map(|v| v.parse::<u64>().map_err(|e| e.to_string())).collect::<Result<Vec<_>, _>>()?;
        if values.len() != rows {
            return Err(format!("column {name} has {} values, expected {rows}", values.len()));
        }
        columns.push(values);
    }
    Ok(Columns { rows, gates, inputs, outputs, columns })
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SliceError {
    Artifact(String),
    /// The message, the statement and the program do not fit together: no honest run exists.
    WitnessMismatch(&'static str),
    Prove(String),
    /// The named coprocessor rejected.
    Rejected { coprocessor: &'static str, reason: String },
    /// The batched opening does not prove the collected claims.
    Opening(String),
}

/// Everything fixed by the program: its shape, the gate table, the SHA-256 maps, the layout.
pub struct System {
    shape: Shape,
    circuit: CircuitTable,
    /// One per block; every block's `hout` is deferred, and after the first its `hin` too.
    sha_maps: Vec<PiopMap>,
    layout: Layout,
    ram: TwistCo,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SliceProof {
    pub opening: SpineOpening,
    /// Absent only under [`Checks`] with `prog` off.
    pub prog: Option<CircuitProof>,
    /// One per block.
    pub sha: Vec<PiopSpineProof>,
    /// Absent only under [`Checks`] with `ram` off.
    pub ram: Option<TwistProof>,
    pub wiring: WiringProof,
}

impl SliceProof {
    /// `(total, [opening, prog, sha, ram, wiring])` in bytes.
    pub fn byte_len(&self) -> (usize, [usize; 5]) {
        let parts = [
            self.opening.byte_len(),
            self.prog.as_ref().map_or(0, CircuitProof::byte_len),
            self.sha.iter().map(PiopSpineProof::byte_len).sum(),
            self.ram.as_ref().map_or(0, |p| p.to_bytes().len()),
            self.wiring.byte_len(),
        ];
        (parts.iter().sum(), parts)
    }
}

/// Wall-clock time of each phase of [`System::prove_table`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Timings {
    pub commit: std::time::Duration,
    pub prog: std::time::Duration,
    pub sha: std::time::Duration,
    pub ram: std::time::Duration,
    pub wiring: std::time::Duration,
    pub open: std::time::Duration,
}

/// What a verifier checks beyond the SHA-256 descriptor. [`System::checks`] is the real set;
/// the tests weaken it to show what each part is for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Checks {
    pub wiring: Wiring,
    /// Whether the program's gate rows are checked.
    pub prog: bool,
    /// Whether the memory trace is checked by Twist.
    pub ram: bool,
}

fn sha_width(_: &str, column: &str) -> usize {
    match column {
        "d" | "h" | "wm7" | "wm16" | "anew" | "enew" => 32,
        c if c.starts_with("hout") || c.starts_with("hin") => 32,
        _ => 1,
    }
}

impl System {
    /// The system for a payload of `k` words, from its embedded gate table (`k` = 4, 8 or 16).
    pub fn embedded(k: usize) -> Result<Self, SliceError> {
        let gates = match k {
            4 => include_str!("../artifacts/sha_msg.gates"),
            8 => include_str!("../artifacts/sha_msg_k8.gates"),
            16 => include_str!("../artifacts/sha_msg_k16.gates"),
            _ => return Err(SliceError::Artifact(format!("no embedded gate table for k = {k}"))),
        };
        Self::new(Shape::new(k), gates)
    }

    /// The columns `panzk-emit` wrote for the embedded run with `k = 4`: the honest run that the
    /// `F_p` descriptor of the same program is proved with. The tests compare them with
    /// [`System::wires`].
    pub fn embedded_columns() -> Result<Columns, SliceError> {
        parse_columns(include_str!("../artifacts/sha_msg.wit")).map_err(SliceError::Artifact)
    }

    /// The system of a gate table emitted by `panzk-zkvm-emit gates` for `shape`.
    pub fn new(shape: Shape, gates: &str) -> Result<Self, SliceError> {
        let err = |e: String| SliceError::Artifact(e);
        let circuit = CircuitTable::parse(gates).map_err(|e| err(format!("{e:?}")))?;
        if circuit.inputs() != 64 * shape.io_words() || circuit.outputs() != 64 * shape.io_words() {
            return Err(err("the gate table does not have the program's interface".into()));
        }
        let sha = Sha256Circuit::get();
        let mut sha_maps = Vec::with_capacity(shape.blocks());
        for b in 0..shape.blocks() {
            let mut cols: Vec<String> = (0..8).map(|i| format!("hout{i}")).collect();
            if b > 0 {
                cols.extend((0..8).map(|i| format!("hin{i}")));
            }
            let deferred: Vec<(&str, &str)> = cols.iter().map(|c| (SHA_TABLE, c.as_str())).collect();
            sha_maps.push(PiopMap::new(sha.descriptor(), &format!("sha{b}"), &deferred, sha_width).map_err(|e| err(format!("{e:?}")))?);
        }
        let params = twist::params(shape.log_cells(), shape.log_cycles()).map_err(|e| err(format!("{e:?}")))?;
        let ram_names: Vec<(String, usize)> = twist::segments(&params).iter().map(|(s, v)| (format!("ram/{s}"), *v)).collect();
        let mut specs = vec![("prog", circuit.segment_vars())];
        for m in &sha_maps {
            specs.extend(m.segments());
        }
        specs.extend(ram_names.iter().map(|(n, v)| (n.as_str(), *v)));
        let layout = Layout::new(&specs).map_err(|e| err(format!("{e:?}")))?;
        let ram = TwistCo::new(&layout, "ram", params, Init::Zero).map_err(|e| err(format!("{e:?}")))?;
        Ok(Self { shape, circuit, sha_maps, layout, ram })
    }

    pub fn shape(&self) -> Shape {
        self.shape
    }

    fn prog(&self) -> CircuitCo<'_> {
        CircuitCo::new(&self.layout, "prog", &self.circuit).expect("the layout has the circuit's segment")
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    /// Number of gates of the compiled program.
    pub fn gates(&self) -> usize {
        self.circuit.rows().len()
    }

    /// Table position of bit `bit` of word `word` of the program's input state.
    fn input_bit(&self, word: usize, bit: usize) -> usize {
        self.prog().position(&self.layout, Wire::O, 64 * word + bit)
    }

    /// Table position of bit `bit` of word `word` of the program's output state.
    fn output_bit(&self, word: usize, bit: usize) -> usize {
        let first = self.gates() - 64 * self.shape.io_words();
        self.prog().position(&self.layout, Wire::O, first + 64 * word + bit)
    }

    fn ram_bit(&self, column: ColumnId, cycle: usize, bit: usize) -> usize {
        self.ram.position(&self.layout, column, cycle, bit)
    }

    fn sha_bit(&self, block: usize, column: &str, bit: usize, row: usize) -> usize {
        self.sha_maps[block].position(&self.layout, SHA_TABLE, column, bit, row).expect("sha column")
    }

    /// Every copy and constant constraint of the statement. This is the whole of the verifier's
    /// knowledge of how the coprocessors are connected and of which bits are public.
    pub fn wiring(&self, stmt: &Statement) -> Wiring {
        let sh = self.shape;
        let log_cells = sh.log_cells();
        let mut w = Wiring::default();
        let digest = le_words(&stmt.digest);
        self.prog().copies(&self.layout, &mut w);

        // The program's input state: `pub` words are constants, response variables are the
        // read values of their cycles.
        for word in 0..sh.io_words() {
            let p = self.input_bit(word, 0);
            match sh.input_role(word) {
                Input::Base => w.fix_word(p, stmt.base, 64),
                Input::Digest(i) => w.fix_word(p, digest[i], 64),
                Input::Zero => w.fix_word(p, 0, 64),
                Input::Ok => w.fix_word(p, 1, 64),
                Input::Response(cycle) => w.equal_run(p, self.ram_bit(ColumnId::Rv, cycle, 0), 64),
            }
        }
        // The program's output state: the result is 0 and the run ended normally; a request
        // variable is an address inside the memory, whose cell index is its cycle's address.
        w.fix_word(self.output_bit(VAR_RESULT, 0), 0, 64);
        w.fix_word(self.output_bit(sh.word_ok(), 0), 1, 64);
        for (cycle, event) in sh.schedule().into_iter().enumerate() {
            let (request, write) = match event {
                Event::Input(cell) => {
                    for i in 0..log_cells {
                        w.fix(self.ram_bit(ColumnId::Wa(i), cycle, 0), (cell >> i) & 1 == 1);
                    }
                    continue;
                }
                Event::Idle => {
                    for i in 0..log_cells {
                        w.fix(self.ram_bit(ColumnId::Ra(i), cycle, 0), true);
                    }
                    (None, false)
                }
                Event::Load { request, .. } | Event::CallRead { request, .. } => (Some(request), false),
                Event::CallWrite { request, .. } => (Some(request), true),
            };
            if let Some(var) = request {
                let p = self.output_bit(var, 0);
                w.fix_word(p, 0, 3);
                w.fix_word(p + 3 + log_cells, stmt.base >> (3 + log_cells), 64 - 3 - log_cells);
                for i in 0..log_cells {
                    w.equal(p + 3 + i, self.ram_bit(ColumnId::Wa(i), cycle, 0));
                }
            }
            if !write {
                // A read-only cycle writes back what it read, to the cell it read.
                for i in 0..log_cells {
                    w.equal(self.ram_bit(ColumnId::Ra(i), cycle, 0), self.ram_bit(ColumnId::Wa(i), cycle, 0));
                }
                w.equal_run(self.ram_bit(ColumnId::Rv, cycle, 0), self.ram_bit(ColumnId::Wv, cycle, 0), 64);
            }
        }

        // The call. Message schedule word `t` of block `b`, bit `j`, is bit `j % 8` of byte
        // `64 b + 4 t + 3 - j / 8` of the padded message (FIPS 180-4 words are big-endian); byte
        // `d` of a byte array in memory is byte `d % 8` of its word `d / 8` (little-endian words).
        let len = sh.payload_bytes();
        let padded: Vec<u8> = pad(&vec![0u8; len]).concat();
        let rows = Sha256Circuit::get().rows();
        for b in 0..sh.blocks() {
            for t in 0..16 {
                for j in 0..32 {
                    let p = self.sha_bit(b, &format!("w{j}"), 0, t);
                    let d = 64 * b + 4 * t + 3 - j / 8;
                    if d < len {
                        w.equal(p, self.ram_bit(ColumnId::Rv, sh.call_reads() + d / 8, 8 * (d % 8) + j % 8));
                    } else {
                        w.fix(p, (padded[d] >> (j % 8)) & 1 == 1);
                    }
                }
            }
            for i in 0..8 {
                let hout = format!("hout{i}");
                let hin = format!("hin{i}");
                for j in 0..32 {
                    for row in (0..rows).filter(|&r| r != FIN_ROW) {
                        w.fix(self.sha_bit(b, &hout, j, row), false);
                        if b > 0 {
                            w.fix(self.sha_bit(b, &hin, j, row), false);
                        }
                    }
                    if b > 0 {
                        // Chaining: this block starts from the previous block's output.
                        w.equal(self.sha_bit(b, &hin, j, FIN_ROW), self.sha_bit(b - 1, &hout, j, FIN_ROW));
                    }
                    if b + 1 == sh.blocks() {
                        // The digest, big-endian words, is what the call's cycles write.
                        let d = 4 * i + 3 - j / 8;
                        w.equal(self.sha_bit(b, &hout, j, FIN_ROW), self.ram_bit(ColumnId::Wv, sh.call_writes() + d / 8, 8 * (d % 8) + j % 8));
                    }
                }
            }
        }
        w
    }

    /// The memory trace of the program on `msg`: the input cycles, then one cycle per event.
    pub fn trace(&self, msg: &Message) -> Result<TwistWitness, SliceError> {
        let sh = self.shape;
        if msg.payload.len() != sh.payload_bytes() {
            return Err(SliceError::Prove(format!("the payload has {} bytes, the program {}", msg.payload.len(), sh.payload_bytes())));
        }
        let words = msg.words();
        let digest = le_words(&dsig_realcrypto::sha256::sha256(&msg.payload));
        let mut mem = vec![0u64; sh.cells()];
        let mut cycles = Vec::with_capacity(sh.cycles());
        for event in sh.schedule() {
            let (cell, value) = match event {
                Event::Input(cell) => (cell, Some(words[cell])),
                Event::Load { cell, .. } | Event::CallRead { cell, .. } => (cell, None),
                Event::CallWrite { cell, word, .. } => (cell, Some(digest[word])),
                Event::Idle => (sh.cells() - 1, None),
            };
            let wv = value.unwrap_or(mem[cell]);
            mem[cell] = wv;
            cycles.push(Cycle { ra: cell as u32, wa: cell as u32, wv });
        }
        TwistWitness::execute(&self.ram.params, &self.ram.init, &cycles).map(|(w, _)| w).map_err(|e| SliceError::Prove(format!("{e:?}")))
    }

    /// The program's input state on a run: the statement's words, zeros, the responses as
    /// the memory trace reads them, and `ok = 1`.
    pub fn input_words(&self, stmt: &Statement, trace: &TwistWitness) -> Vec<u64> {
        let digest = le_words(&stmt.digest);
        (0..self.shape.io_words()).map(|word| match self.shape.input_role(word) {
            Input::Base => stmt.base,
            Input::Digest(i) => digest[i],
            Input::Zero => 0,
            Input::Ok => 1,
            Input::Response(cycle) => trace.rv[cycle],
        }).collect()
    }

    /// The program's wires on an input state: the gate table run forward.
    pub fn wires(&self, input: &[u64]) -> Vec<bool> {
        assert_eq!(input.len(), self.shape.io_words(), "one word per port");
        let bits: Vec<bool> = (0..64 * input.len()).map(|i| (input[i / 64] >> (i % 64)) & 1 == 1).collect();
        self.circuit.eval(&bits)
    }

    /// The program's output state in `wires`.
    pub fn output_words(&self, wires: &[bool]) -> Vec<u64> {
        let first = self.gates() - 64 * self.shape.io_words();
        (0..self.shape.io_words()).map(|w| (0..64).fold(0u64, |acc, b| acc | ((wires[first + 64 * w + b] as u64) << b))).collect()
    }

    /// The committed table for an honest run of `msg`.
    pub fn table(&self, stmt: &Statement, msg: &Message) -> Result<Vec<u64>, SliceError> {
        let trace = self.trace(msg)?;
        let wires = self.wires(&self.input_words(stmt, &trace));
        self.table_from(msg, &trace, &wires)
    }

    /// The committed table from its parts, honest or not: the program's wires, the compression
    /// of `msg`'s padded payload, and the memory trace.
    pub fn table_from(&self, msg: &Message, trace: &TwistWitness, wires: &[bool]) -> Result<Vec<u64>, SliceError> {
        self.table_with(trace, wires, &hash_trace(&msg.payload))
    }

    /// [`System::table_from`] with the compressions given, one per block, honest or not.
    pub fn table_with(&self, trace: &TwistWitness, wires: &[bool], compressions: &[CompressionTrace]) -> Result<Vec<u64>, SliceError> {
        let fail = |e: String| SliceError::Prove(e);
        if compressions.len() != self.sha_maps.len() {
            return Err(fail("one compression per block".into()));
        }
        let mut words = vec![0u64; self.layout.words()];
        self.prog().fill(&self.layout, wires, &mut words);
        let sha = Sha256Circuit::get();
        for (map, ct) in self.sha_maps.iter().zip(compressions) {
            map.fill(&self.layout, &sha.witness(&sha.trace_of(ct)), &mut words).map_err(|e| fail(format!("{e:?}")))?;
        }
        self.ram.fill(&self.layout, trace, &mut words).map_err(|e| fail(format!("{e:?}")))?;
        Ok(words)
    }

    /// Table position of bit 0 of word `word` of the program's input state (its 64 bits are
    /// consecutive).
    pub fn wiring_input_position(&self, word: usize) -> usize {
        self.input_bit(word, 0)
    }

    /// Table positions of the message-schedule bits that are wired to the call's reads.
    pub fn wiring_schedule_positions(&self) -> Vec<usize> {
        let len = self.shape.payload_bytes();
        let mut out = Vec::new();
        for b in 0..self.shape.blocks() {
            for t in 0..16 {
                for j in 0..32 {
                    if 64 * b + 4 * t + 3 - j / 8 < len {
                        out.push(self.sha_bit(b, &format!("w{j}"), 0, t));
                    }
                }
            }
        }
        out
    }

    /// Table positions of the `H_in` bits of block `b >= 1` that are wired to block `b - 1`'s
    /// `H_out`.
    pub fn wiring_chain_positions(&self, b: usize) -> Vec<usize> {
        assert!(b >= 1 && b < self.shape.blocks(), "a chained block");
        (0..8).flat_map(|i| (0..32).map(move |j| (i, j))).map(|(i, j)| self.sha_bit(b, &format!("hin{i}"), j, FIN_ROW)).collect()
    }

    /// Whether `words` satisfies the wiring of `checks`.
    pub fn wiring_holds(&self, checks: &Checks, words: &[u64]) -> bool {
        checks.wiring.holds(&dsig_spine::Bits { layout: &self.layout, words })
    }

    /// The checks of the real verifier.
    pub fn checks(&self, stmt: &Statement) -> Checks {
        Checks { wiring: self.wiring(stmt), prog: true, ram: true }
    }

    /// Prove the statement for the run of the program on `msg`. If that run does not end with
    /// the result `0` (a wrong magic, length or digest) there is nothing to prove, and this
    /// returns [`SliceError::WitnessMismatch`].
    pub fn prove(&self, stmt: &Statement, msg: &Message, seed: [u8; 32]) -> Result<SliceProof, SliceError> {
        let words = self.table(stmt, msg)?;
        let checks = self.checks(stmt);
        if !checks.wiring.holds(&dsig_spine::Bits { layout: &self.layout, words: &words }) {
            return Err(SliceError::WitnessMismatch("the program does not accept this message for this statement"));
        }
        self.prove_table(stmt, msg, words, &checks, seed)
    }

    /// Run the provers on an arbitrary table. A table that does not satisfy the relations gives
    /// an error or a proof that the verifier with the same `checks` rejects.
    pub fn prove_table(
        &self,
        stmt: &Statement,
        msg: &Message,
        words: Vec<u64>,
        checks: &Checks,
        seed: [u8; 32],
    ) -> Result<SliceProof, SliceError> {
        self.prove_table_with(stmt, words, &hash_trace(&msg.payload), checks, seed)
    }

    /// [`System::prove_table`] with the compressions the table holds given, one per block.
    pub fn prove_table_with(
        &self,
        stmt: &Statement,
        words: Vec<u64>,
        compressions: &[CompressionTrace],
        checks: &Checks,
        seed: [u8; 32],
    ) -> Result<SliceProof, SliceError> {
        self.prove_table_timed(stmt, words, compressions, checks, seed).map(|(proof, _)| proof)
    }

    /// [`System::prove_table`], also returning how long each phase took.
    pub fn prove_table_timed(
        &self,
        stmt: &Statement,
        words: Vec<u64>,
        compressions: &[CompressionTrace],
        checks: &Checks,
        seed: [u8; 32],
    ) -> Result<(SliceProof, Timings), SliceError> {
        let fail = |e: String| SliceError::Prove(e);
        if !stmt.base.is_multiple_of(8 * self.shape.cells() as u64) {
            return Err(fail("base is not a multiple of the memory size".into()));
        }
        let mut times = Timings::default();
        let mut clock = std::time::Instant::now();
        let mut lap = |slot: &mut std::time::Duration| {
            *slot = clock.elapsed();
            clock = std::time::Instant::now();
        };
        let mut rng = XofRng::from_seed(seed);
        let mut t = BinTranscript::new(PROTOCOL);
        let sha = Sha256Circuit::get();
        let sha_witness: Vec<_> = compressions.iter().map(|ct| sha.witness(&sha.trace_of(ct))).collect();
        lap(&mut times.commit);
        let mut p = SpineProver::commit(self.layout.clone(), words, TARGET, &statement_bytes(stmt), &mut t).map_err(|e| fail(format!("{e:?}")))?;
        lap(&mut times.commit);
        let prog = match checks.prog {
            true => Some(p.run(&self.prog(), &mut rng, &mut t).map_err(|e| fail(format!("prog: {e:?}")))?),
            false => None,
        };
        lap(&mut times.prog);
        let mut sha = Vec::with_capacity(self.sha_maps.len());
        for (map, witness) in self.sha_maps.iter().zip(&sha_witness) {
            sha.push(p.run(&PiopProver { map, witness }, &mut rng, &mut t).map_err(|e| fail(format!("sha: {e:?}")))?);
        }
        lap(&mut times.sha);
        let ram = match checks.ram {
            true => Some(p.run(&self.ram, &mut rng, &mut t).map_err(|e| fail(format!("ram: {e:?}")))?),
            false => None,
        };
        lap(&mut times.ram);
        let wiring = p.run(&checks.wiring, &mut rng, &mut t).map_err(|e| fail(format!("wiring: {e:?}")))?;
        lap(&mut times.wiring);
        let opening = p.open(&mut t).map_err(|e| fail(format!("{e:?}")))?;
        lap(&mut times.open);
        Ok((SliceProof { opening, prog, sha, ram, wiring }, times))
    }

    /// Verify `proof` for `stmt`.
    pub fn verify(&self, stmt: &Statement, proof: &SliceProof) -> Result<(), SliceError> {
        self.verify_with(stmt, proof, &self.checks(stmt))
    }

    /// [`System::verify`] with the checks given explicitly.
    pub fn verify_with(&self, stmt: &Statement, proof: &SliceProof, checks: &Checks) -> Result<(), SliceError> {
        if !stmt.base.is_multiple_of(8 * self.shape.cells() as u64) {
            return Err(SliceError::Rejected { coprocessor: "statement", reason: "base is not a multiple of the memory size".into() });
        }
        let rejected = |coprocessor: &'static str| move |reason: String| SliceError::Rejected { coprocessor, reason };
        let mut t = BinTranscript::new(PROTOCOL);
        let mut v = SpineVerifier::new(self.layout.clone(), &proof.opening.commitment, TARGET, &statement_bytes(stmt), &mut t)
            .map_err(|e| SliceError::Opening(format!("{e:?}")))?;
        match (checks.prog, &proof.prog) {
            (true, Some(prog)) => v.run(&self.prog(), prog, &mut t).map_err(|e| rejected("prog")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(SliceError::Rejected { coprocessor: "prog", reason: "proof presence".into() }),
        }
        let sha = Sha256Circuit::get();
        if proof.sha.len() != self.sha_maps.len() {
            return Err(SliceError::Rejected { coprocessor: "sha", reason: "one proof per block".into() });
        }
        for (b, (map, sp)) in self.sha_maps.iter().zip(&proof.sha).enumerate() {
            // Block 0 starts from the FIPS 180-4 initial value; later blocks' `H_in` is deferred
            // and chained by the wiring, so the value given here is not read.
            let public = sha.public_inputs(if b == 0 { &H0 } else { &[0; 8] }, &[0; 8]);
            v.run(&PiopVerifier { map, public: &public }, sp, &mut t).map_err(|e| rejected("sha")(format!("{e:?}")))?;
        }
        match (checks.ram, &proof.ram) {
            (true, Some(ram)) => v.run(&self.ram, ram, &mut t).map_err(|e| rejected("ram")(format!("{e:?}")))?,
            (false, None) => {}
            _ => return Err(SliceError::Rejected { coprocessor: "ram", reason: "proof presence".into() }),
        }
        v.run(&checks.wiring, &proof.wiring, &mut t).map_err(|e| rejected("wiring")(format!("{e:?}")))?;
        v.finish(&proof.opening.pcs, &mut t).map_err(|e| SliceError::Opening(format!("{e:?}")))
    }
}

fn statement_bytes(stmt: &Statement) -> Vec<u8> {
    let mut out = stmt.base.to_le_bytes().to_vec();
    out.extend_from_slice(&stmt.digest);
    out
}
